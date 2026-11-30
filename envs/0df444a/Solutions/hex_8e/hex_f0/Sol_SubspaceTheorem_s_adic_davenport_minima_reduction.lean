-- Prove2me | solution 1 for SubspaceTheorem.s_adic_davenport_minima_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-28T12:49:59.651345+00:00
-- url     : https://prove2.me/submissions/4fe727b5-943c-4aa4-98ad-1e9fd79af884

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-! ===== M1_PIDIndexDet.lean ===== -/

/-! ### Section 1.1: Full-rank Smith Normal Form wrapper over a PID -/

/-- If a submodule `K ≤ (Fin n → R)` over a PID contains `c • ⊤` for some `c ≠ 0`,
then `K` has full rank `n`. -/
lemma finrank_eq_of_smul_mem {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (K : Submodule R (Fin n → R)) (c : R) (hc : c ≠ 0)
    (hK : ∀ x : Fin n → R, c • x ∈ K) :
    Module.finrank R K = n := by
  have hle : Module.finrank R K ≤ n := by
    have h1 := Submodule.finrank_le K
    rwa [Module.finrank_fin_fun] at h1
  have hge : n ≤ Module.finrank R K := by
    let φ : (Fin n → R) →ₗ[R] K :=
      { toFun := fun x => ⟨c • x, hK x⟩
        map_add' := fun x y => by ext i; dsimp; ring
        map_smul' := fun r x => by ext i; dsimp; ring }
    have hinj : Function.Injective φ := by
      intro x y hxy
      ext i
      have hi : c * x i = c * y i := congrArg (fun v => v.1 i) hxy
      exact mul_left_cancel₀ hc hi
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fin_fun] at h1
  exact le_antisymm hle hge

/-- Full-rank specialization of Mathlib's `Submodule.smithNormalForm` for `Fin n → R`. -/
lemma smith_full_rank {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (K : Submodule R (Fin n → R)) (c : R) (hc : c ≠ 0)
    (hK : ∀ x : Fin n → R, c • x ∈ K) :
    ∃ (bM : Module.Basis (Fin n) R (Fin n → R))
      (bK : Module.Basis (Fin n) R K)
      (a : Fin n → R),
      (∀ i, (bK i : Fin n → R) = a i • bM i) ∧
      (∀ i, a i ≠ 0) := by
  have hrank : Module.finrank R K = Module.finrank R (Fin n → R) := by
    rw [finrank_eq_of_smul_mem K c hc hK, Module.finrank_fin_fun]
  let b0 : Module.Basis (Fin n) R (Fin n → R) := Pi.basisFun R (Fin n)
  obtain ⟨bM, a, bK, hrel⟩ := Submodule.exists_smith_normal_form_of_rank_eq b0 hrank
  refine ⟨bM, bK, a, hrel, fun i ha0 => ?_⟩
  apply bK.ne_zero i
  apply Subtype.ext
  change (bK i : Fin n → R) = 0
  rw [hrel i, ha0, zero_smul]

/-! ### Section 1.2: Unified PID quotient cardinality and determinant relation -/

/-- For any full-rank submodule `K ≤ (Fin n → R)` over a PID, constructs a basis matrix `B`
whose columns span `K` (`LinearMap.range B.mulVecLin = K`), together with Smith diagonal
entries `a : Fin n → R` giving both `Associated B.det (∏ i, a i)` and the quotient cardinality. -/
lemma pid_basis_quotient_card {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (K : Submodule R (Fin n → R)) (c : R) (hc : c ≠ 0)
    (hK : ∀ x : Fin n → R, c • x ∈ K) :
    ∃ (B : Matrix (Fin n) (Fin n) R) (a : Fin n → R),
      LinearMap.range B.mulVecLin = K ∧
      (∀ i, a i ≠ 0) ∧
      Associated B.det (∏ i : Fin n, a i) ∧
      Nat.card ((Fin n → R) ⧸ K) = ∏ i : Fin n, Nat.card (R ⧸ Ideal.span ({a i} : Set R)) := by
  obtain ⟨bM, bK, a, hrel, ha⟩ := smith_full_rank K c hc hK
  let B : Matrix (Fin n) (Fin n) R := Matrix.of (fun r j => (bK j : Fin n → R) r)
  let P : Matrix (Fin n) (Fin n) R := Matrix.of (fun r j => bM j r)
  -- 1. `LinearMap.range B.mulVecLin = K`
  have hrange : LinearMap.range B.mulVecLin = K := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      have hsum : B.mulVecLin v = ∑ j : Fin n, v j • (bK j : Fin n → R) := by
        ext r
        simp [B, Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem K (fun j _ => Submodule.smul_mem K (v j) (bK j).2)
    · intro hx
      refine ⟨fun j => bK.repr ⟨x, hx⟩ j, ?_⟩
      have hrec : (∑ j : Fin n, bK.repr ⟨x, hx⟩ j • (bK j : Fin n → R)) = x := by
        change (∑ j : Fin n, ((bK.repr ⟨x, hx⟩ j • bK j : K) : Fin n → R)) = x
        rw [← AddSubmonoidClass.coe_finsetSum]
        exact congrArg Subtype.val (bK.sum_repr ⟨x, hx⟩)
      ext r
      have hr := congrFun hrec r
      simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hr
  -- 2. `Associated B.det (∏ i, a i)` via `B = P * diagonal a` with `IsUnit P.det`
  have hBP : B = P * Matrix.diagonal a := by
    ext r j
    simp [B, P, Matrix.mul_diagonal, hrel j, mul_comm]
  have hP_unit : IsUnit P.det := by
    let Q : Matrix (Fin n) (Fin n) R :=
      Matrix.of (fun i r => bM.repr (Pi.basisFun R (Fin n) r) i)
    have hPQ : P * Q = 1 := by
      ext r s
      simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hsum := congrFun (bM.sum_repr (Pi.basisFun R (Fin n) s)) r
      simpa [Pi.basisFun_apply, Pi.single_apply, mul_comm] using hsum
    have hdet : P.det * Q.det = 1 := by
      rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact ⟨⟨P.det, Q.det, hdet, mul_comm P.det Q.det ▸ hdet⟩, rfl⟩
  have hassoc : Associated B.det (∏ i : Fin n, a i) := by
    rw [hBP, Matrix.det_mul, Matrix.det_diagonal]
    refine ⟨hP_unit.unit⁻¹, ?_⟩
    calc
      P.det * (∏ i : Fin n, a i) * ((hP_unit.unit⁻¹ : Rˣ) : R)
          = (P.det * ((hP_unit.unit⁻¹ : Rˣ) : R)) * ∏ i : Fin n, a i := by ring
      _ = 1 * ∏ i : Fin n, a i := by simp
      _ = ∏ i : Fin n, a i := one_mul _
  -- 3. Quotient isomorphism `((Fin n → R) ⧸ K) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {a i}`
  let Φ : (Fin n → R) →ₗ[R] (∀ i : Fin n, R ⧸ Ideal.span ({a i} : Set R)) :=
    { toFun := fun x i => Ideal.Quotient.mk (Ideal.span ({a i} : Set R)) (bM.repr x i)
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun r x => by
        ext i
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        rfl }
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    choose r hr using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨bM.repr.symm (Finsupp.equivFunOnFinite.symm r), ?_⟩
    ext i
    simp [Φ, hr i]
  have hΦ_ker : LinearMap.ker Φ = K := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Φ]
    constructor
    · intro hdiv
      have hdiv' : ∀ i : Fin n, ∃ q : R, bM.repr x i = a i * q := fun i =>
        Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp (hdiv i))
      choose q hq using hdiv'
      have hx : x = ∑ i : Fin n, q i • (bK i : Fin n → R) := by
        calc
          x = ∑ i : Fin n, bM.repr x i • bM i := (bM.sum_repr x).symm
          _ = ∑ i : Fin n, (a i * q i) • bM i := by
                refine Finset.sum_congr rfl (fun i _ => ?_); rw [hq i]
          _ = ∑ i : Fin n, q i • (a i • bM i) := by
                refine Finset.sum_congr rfl (fun i _ => ?_); rw [mul_comm, mul_smul]
          _ = ∑ i : Fin n, q i • (bK i : Fin n → R) := by
                refine Finset.sum_congr rfl (fun i _ => ?_); rw [hrel i]
      rw [hx]
      exact Submodule.sum_mem K (fun i _ => Submodule.smul_mem K (q i) (bK i).2)
    · intro hx i
      have h1 : x = ∑ j : Fin n, bK.repr ⟨x, hx⟩ j • (bK j : Fin n → R) := by
        change x = ∑ j : Fin n, ((bK.repr ⟨x, hx⟩ j • bK j : K) : Fin n → R)
        rw [← AddSubmonoidClass.coe_finsetSum]
        exact (congrArg Subtype.val (bK.sum_repr ⟨x, hx⟩)).symm
      have hrec : x = ∑ j : Fin n, (bK.repr ⟨x, hx⟩ j * a j) • bM j := by
        calc
          x = ∑ j : Fin n, bK.repr ⟨x, hx⟩ j • (bK j : Fin n → R) := h1
          _ = ∑ j : Fin n, (bK.repr ⟨x, hx⟩ j * a j) • bM j := by
                refine Finset.sum_congr rfl (fun j _ => ?_); rw [hrel j, mul_smul]
      have hcoeff : bM.repr x i = bK.repr ⟨x, hx⟩ i * a i := by
        conv_lhs => rw [hrec]
        simp [map_sum, map_smul, Finsupp.single_apply]
      change Ideal.Quotient.mk (Ideal.span ({a i} : Set R)) (bM.repr x i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨bK.repr ⟨x, hx⟩ i, by rw [hcoeff, mul_comm]⟩
  let eQuot : ((Fin n → R) ⧸ K) ≃ₗ[R] (∀ i : Fin n, R ⧸ Ideal.span ({a i} : Set R)) :=
    (Submodule.quotEquivOfEq K (LinearMap.ker Φ) hΦ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj)
  have hcard : Nat.card ((Fin n → R) ⧸ K) =
      ∏ i : Fin n, Nat.card (R ⧸ Ideal.span ({a i} : Set R)) := by
    rw [Nat.card_congr eQuot.toEquiv, Nat.card_pi]
  exact ⟨B, a, hrange, ha, hassoc, hcard⟩

/-- If `N` and `B` are nonsingular `n × n` matrices over an integral domain with the same
column space `LinearMap.range`, then their determinants are associated. -/
lemma associated_det_of_range_eq {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {B N : Matrix (Fin n) (Fin n) R}
    (hB : B.det ≠ 0) (hN : N.det ≠ 0)
    (hrange : LinearMap.range B.mulVecLin = LinearMap.range N.mulVecLin) :
    Associated N.det B.det := by
  have hcolN : ∀ j : Fin n, ∃ u : Fin n → R, B.mulVec u = fun i => N i j := by
    intro j
    have hmem : (fun i => N i j) ∈ LinearMap.range B.mulVecLin := by
      rw [hrange]
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simpa [Matrix.mulVecLin_apply] using hmem
  have hcolB : ∀ j : Fin n, ∃ v : Fin n → R, N.mulVec v = fun i => B i j := by
    intro j
    have hmem : (fun i => B i j) ∈ LinearMap.range N.mulVecLin := by
      rw [← hrange]
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simpa [Matrix.mulVecLin_apply] using hmem
  choose u hu using hcolN
  choose v hv using hcolB
  let U : Matrix (Fin n) (Fin n) R := Matrix.of (fun r j => u j r)
  let V : Matrix (Fin n) (Fin n) R := Matrix.of (fun r j => v j r)
  have hBU : B * U = N := by
    ext i j
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hu j) i
  have hNV : N * V = B := by
    ext i j
    simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hv j) i
  have hdet1 : B.det * (U.det * V.det) = B.det * 1 := by
    calc
      B.det * (U.det * V.det) = (B * U * V).det := by simp [Matrix.det_mul, mul_assoc]
      _ = (N * V).det := by rw [hBU]
      _ = B.det * 1 := by rw [hNV, mul_one]
  have hUV : U.det * V.det = 1 := mul_left_cancel₀ hB hdet1
  have hU_unit : IsUnit U.det := ⟨⟨U.det, V.det, hUV, mul_comm U.det V.det ▸ hUV⟩, rfl⟩
  refine ⟨hU_unit.unit⁻¹, ?_⟩
  rw [← hBU, Matrix.det_mul]
  calc
    B.det * U.det * ((hU_unit.unit⁻¹ : Rˣ) : R)
        = B.det * (U.det * ((hU_unit.unit⁻¹ : Rˣ) : R)) := by ring
    _ = B.det * 1 := by simp
    _ = B.det := mul_one _

/-! ### Section 1.3: Specialization to `ℤ` -/

lemma natCard_int_quotient_span (a : ℤ) (_ha : a ≠ 0) :
    Nat.card (ℤ ⧸ Ideal.span ({a} : Set ℤ)) = a.natAbs := by
  have hspan : Ideal.span ({a} : Set ℤ) = Ideal.span ({(a.natAbs : ℤ)} : Set ℤ) :=
    Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs a)
  rw [hspan]
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod a.natAbs).toEquiv, Nat.card_zmod]

/-- Every full-rank `ℤ`-submodule `K ≤ (Fin n → ℤ)` admits a basis matrix `B : Matrix (Fin n) (Fin n) ℤ`
with `LinearMap.range B.mulVecLin = K` and `Nat.card ((Fin n → ℤ) ⧸ K) = B.det.natAbs`. -/
lemma int_quotient_card_eq_det {n : ℕ} (K : Submodule ℤ (Fin n → ℤ))
    (c : ℤ) (hc : c ≠ 0) (hK : ∀ x : Fin n → ℤ, c • x ∈ K) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      LinearMap.range B.mulVecLin = K ∧
      Nat.card ((Fin n → ℤ) ⧸ K) = B.det.natAbs := by
  obtain ⟨B, a, hrange, ha, hassoc, hcard⟩ := pid_basis_quotient_card K c hc hK
  refine ⟨B, hrange, ?_⟩
  rw [hcard]
  have hprod_natAbs : ∀ s : Finset (Fin n), (∏ i ∈ s, (a i).natAbs) = (∏ i ∈ s, a i).natAbs := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Int.natAbs_mul, ih]
  have hprod : (∏ i : Fin n, Nat.card (ℤ ⧸ Ideal.span ({a i} : Set ℤ))) =
      (∏ i : Fin n, a i).natAbs := by
    rw [← hprod_natAbs Finset.univ]
    refine Finset.prod_congr rfl (fun i _ => natCard_int_quotient_span (a i) (ha i))
  rw [hprod]
  obtain ⟨u, hu⟩ := hassoc
  have hu_abs : (u : ℤ).natAbs = 1 := by
    have h1 : ((u : ℤ) * (u⁻¹ : ℤˣ)).natAbs = 1 := by simp
    rw [Int.natAbs_mul] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  rw [← hu, Int.natAbs_mul, hu_abs, mul_one]

/-! ### Section 1.4: Specialization to `ℤ_[p]` -/

lemma natCard_padicInt_quotient_pow (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Nat.card (ℤ_[p] ⧸ Ideal.span ({(p : ℤ_[p]) ^ r} : Set ℤ_[p])) = p ^ r := by
  have hsurj : Function.Surjective (PadicInt.toZModPow r : ℤ_[p] →+* ZMod (p ^ r)) :=
    ZMod.ringHom_surjective _
  have hker : RingHom.ker (PadicInt.toZModPow r : ℤ_[p] →+* ZMod (p ^ r)) =
      Ideal.span ({(p : ℤ_[p]) ^ r} : Set ℤ_[p]) :=
    PadicInt.ker_toZModPow r
  let e : (ℤ_[p] ⧸ Ideal.span ({(p : ℤ_[p]) ^ r} : Set ℤ_[p])) ≃+* ZMod (p ^ r) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

lemma natCard_padicInt_quotient_span (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (hx : x ≠ 0) :
    Nat.card (ℤ_[p] ⧸ Ideal.span ({x} : Set ℤ_[p])) = p ^ x.valuation := by
  have hassoc : Associated x ((p : ℤ_[p]) ^ x.valuation) := by
    refine ⟨(PadicInt.unitCoeff hx)⁻¹, ?_⟩
    have hspec := PadicInt.unitCoeff_spec hx
    -- `x = (unitCoeff hx : ℤ_[p]) * p ^ x.valuation`
    calc
      x * ((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ)
          = (PadicInt.unitCoeff hx : ℤ_[p]) * (p : ℤ_[p]) ^ x.valuation *
              ((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) := by rw [← hspec]
      _ = ((PadicInt.unitCoeff hx : ℤ_[p]) * ((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ)) *
              (p : ℤ_[p]) ^ x.valuation := by ring
      _ = (p : ℤ_[p]) ^ x.valuation := by simp
  rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc]
  exact natCard_padicInt_quotient_pow p x.valuation

lemma padicInt_valuation_unit (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    (u : ℤ_[p]).valuation = 0 := by
  have hmul : ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])).valuation =
      (u : ℤ_[p]).valuation + ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).valuation :=
    PadicInt.valuation_mul u.ne_zero u⁻¹.ne_zero
  have h1 : ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])).valuation = 0 := by
    simp [PadicInt.valuation_one]
  omega

lemma padicInt_valuation_prod {ι : Type*} (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (f : ι → ℤ_[p]) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).valuation = ∑ i ∈ s, (f i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PadicInt.valuation_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [PadicInt.valuation_mul ha0 hs0,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- For any nonsingular matrix `N : Matrix (Fin n) (Fin n) ℤ_[p]`,
`Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range N.mulVecLin) = p ^ N.det.valuation`. -/
lemma padicInt_quotient_card_eq_pow_valuation
    (p : ℕ) [Fact p.Prime] {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ_[p])
    (hN : N.det ≠ 0) :
    Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range N.mulVecLin) = p ^ N.det.valuation := by
  let K : Submodule ℤ_[p] (Fin n → ℤ_[p]) := LinearMap.range N.mulVecLin
  have hK : ∀ x : Fin n → ℤ_[p], N.det • x ∈ K := by
    intro x
    refine ⟨N.adjugate.mulVec x, ?_⟩
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec]
  obtain ⟨B, a, hrange, ha, hassocB, hcard⟩ := pid_basis_quotient_card K N.det hN hK
  have hB_det : B.det ≠ 0 := by
    intro h0
    have hprod0 : (∏ i : Fin n, a i) = 0 := by
      obtain ⟨u, hu⟩ := hassocB
      rw [h0, zero_mul] at hu
      exact hu.symm
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => ha i) hprod0
  have hassocN : Associated N.det (∏ i : Fin n, a i) :=
    (associated_det_of_range_eq hB_det hN hrange).trans hassocB
  obtain ⟨u, hu⟩ := hassocN
  have hprod_ne : (∏ i : Fin n, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have hval : N.det.valuation = ∑ i : Fin n, (a i).valuation := by
    have h1 : (∏ i : Fin n, a i).valuation = N.det.valuation + (u : ℤ_[p]).valuation := by
      rw [← hu]
      exact PadicInt.valuation_mul hN u.ne_zero
    rw [padicInt_valuation_unit p u, add_zero] at h1
    rw [← h1, padicInt_valuation_prod p Finset.univ a (fun i _ => ha i)]
  rw [hcard, hval, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i _ => natCard_padicInt_quotient_span p (a i) (ha i))

/-! ===== M2_SAdicLattice.lean ===== -/

lemma zpow_sum_eq {α : Type*} [Field α] {ι : Type*} (a : α) (ha : a ≠ 0)
    (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

lemma padicInt_mulVec_coe {n p : ℕ} [Fact p.Prime]
    (N : Matrix (Fin n) (Fin n) ℤ_[p]) (u : Fin n → ℤ_[p]) (r : Fin n) :
    (N.map ((↑) : ℤ_[p] → ℚ_[p])).mulVec (fun s => (u s : ℚ_[p])) r =
      ((N.mulVec u r : ℤ_[p]) : ℚ_[p]) := by
  let coeHom : ℤ_[p] →+* ℚ_[p] :=
    { toFun := (↑), map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  change (∑ x, coeHom (N r x) * coeHom (u x)) = coeHom (∑ x, N r x * u x)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun x _ => (coeHom.map_mul _ _).symm)

/-! ### Section 2.1: S-integer and S-adic lattice predicates -/

/-- A rational vector lies in `ℤ[1/S]^n` (matching the exact formalization note). -/
def IsSInt {n : ℕ} (S : Finset ℕ) (y : Fin n → ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
    ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z

/-- Membership in the `S`-adic lattice `Λ(Q)`. -/
def InSAdicLattice {n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (e_p : ℕ → Fin n → ℚ) (Q : ℕ) (y : Fin n → ℚ) : Prop :=
  IsSInt S y ∧
  ∀ (p : ℕ) (hp : p ∈ S),
    haveI : Fact p.Prime := ⟨hS p hp⟩
    ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)

/-! ### Section 2.2: Single-prime discretization and denominator clearing -/

/-- Integer floor exponent `m = ⌊log_p(Q^e)⌋` matching the discrete value group of `ℚ_[p]`. -/
noncomputable def padicExp (p Q : ℕ) (e : ℚ) : ℤ :=
  Int.floor (Real.log ((Q : ℝ) ^ (e : ℝ)) / Real.log (p : ℝ))

lemma padicExp_bounds (p Q : ℕ) [hp : Fact p.Prime] (hQ : 2 ≤ Q) (e : ℚ) :
    (p : ℝ) ^ (padicExp p Q e) ≤ (Q : ℝ) ^ (e : ℝ) ∧
    (Q : ℝ) ^ (e : ℝ) < (p : ℝ) ^ (padicExp p Q e + 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQe0 : 0 < (Q : ℝ) ^ (e : ℝ) := Real.rpow_pos_of_pos hQ0 _
  set m : ℤ := padicExp p Q e
  have hle : (m : ℝ) * Real.log (p : ℝ) ≤ Real.log ((Q : ℝ) ^ (e : ℝ)) := by
    exact (le_div_iff₀ hlogp).mp (Int.floor_le _)
  have hlt : Real.log ((Q : ℝ) ^ (e : ℝ)) < ((m : ℝ) + 1) * Real.log (p : ℝ) := by
    exact (div_lt_iff₀ hlogp).mp (Int.lt_floor_add_one _)
  constructor
  · calc
      (p : ℝ) ^ m = (p : ℝ) ^ (m : ℝ) := (Real.rpow_intCast (p : ℝ) m).symm
      _ = Real.exp (Real.log (p : ℝ) * (m : ℝ)) := Real.rpow_def_of_pos hp0 _
      _ = Real.exp ((m : ℝ) * Real.log (p : ℝ)) := by ring_nf
      _ ≤ Real.exp (Real.log ((Q : ℝ) ^ (e : ℝ))) := Real.exp_le_exp.mpr hle
      _ = (Q : ℝ) ^ (e : ℝ) := Real.exp_log hQe0
  · calc
      (Q : ℝ) ^ (e : ℝ) = Real.exp (Real.log ((Q : ℝ) ^ (e : ℝ))) := (Real.exp_log hQe0).symm
      _ < Real.exp (((m : ℝ) + 1) * Real.log (p : ℝ)) := Real.exp_lt_exp.mpr hlt
      _ = Real.exp (Real.log (p : ℝ) * ((m + 1 : ℤ) : ℝ)) := by push_cast; ring_nf
      _ = (p : ℝ) ^ ((m + 1 : ℤ) : ℝ) := (Real.rpow_def_of_pos hp0 _).symm
      _ = (p : ℝ) ^ (m + 1) := Real.rpow_intCast (p : ℝ) (m + 1)

/-- Exact equivalence between `‖z‖ ≤ Q^e` and `‖p^m * z‖ ≤ 1` in `ℚ_[p]`. -/
lemma padic_norm_le_rpow_iff (p Q : ℕ) [hp : Fact p.Prime] (hQ : 2 ≤ Q) (e : ℚ) (z : ℚ_[p]) :
    ‖z‖ ≤ (Q : ℝ) ^ (e : ℝ) ↔ ‖(p : ℚ_[p]) ^ (padicExp p Q e) * z‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set m : ℤ := padicExp p Q e
  obtain ⟨hle, hlt⟩ := padicExp_bounds p Q hQ e
  have hpm : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-m) := by
    rw [norm_zpow, Padic.norm_p, inv_zpow', zpow_neg]
  have hiff1 : ‖z‖ ≤ (p : ℝ) ^ m ↔ ‖(p : ℚ_[p]) ^ m * z‖ ≤ 1 := by
    rw [norm_mul, hpm]
    constructor
    · intro hz
      calc
        (p : ℝ) ^ (-m) * ‖z‖ ≤ (p : ℝ) ^ (-m) * (p : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hz (zpow_nonneg hp0.le _)
        _ = 1 := by rw [← zpow_add₀ hp0.ne', neg_add_cancel, zpow_zero]
    · intro hz
      calc
        ‖z‖ = (p : ℝ) ^ m * ((p : ℝ) ^ (-m) * ‖z‖) := by
              rw [← mul_assoc, ← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero, one_mul]
        _ ≤ (p : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left hz (zpow_nonneg hp0.le _)
        _ = (p : ℝ) ^ m := mul_one _
  rw [← hiff1]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · simp [hz0, zpow_nonneg hp0.le]
    · rw [Padic.norm_eq_zpow_neg_valuation hz0] at hz ⊢
      have hlt' : (p : ℝ) ^ (-z.valuation) < (p : ℝ) ^ (m + 1) := lt_of_le_of_lt hz hlt
      have hidx : -z.valuation < m + 1 := (zpow_lt_zpow_iff_right₀ hp1).mp hlt'
      exact (zpow_le_zpow_iff_right₀ hp1).mpr (by omega)
  · intro hz
    exact le_trans hz hle

/-- Every finite family of elements in `ℚ_[p]` can be cleared into `ℤ_[p]` by a single power `p^k`. -/
lemma exists_padic_clear_matrix {n : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℚ_[p]) (hM : M.det ≠ 0) :
    ∃ k : ℕ,
      (∀ i j, ‖(p : ℚ_[p]) ^ k * M i j‖ ≤ 1) ∧
      (∀ i j, ‖(p : ℚ_[p]) ^ k * M⁻¹ i j‖ ≤ 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hsingle : ∀ w : ℚ_[p], ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → ‖(p : ℚ_[p]) ^ k' * w‖ ≤ 1 := by
    intro w
    by_cases hw : w = 0
    · exact ⟨0, fun k' _ => by simp [hw]⟩
    · refine ⟨(-w.valuation).toNat, fun k' hk' => ?_⟩
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, Padic.norm_eq_zpow_neg_valuation hw]
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hp0.ne']
      have hexp : -(k' : ℤ) + -w.valuation ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ hp1.le hexp
  choose k1 hk1 using fun ij : Fin n × Fin n => hsingle (M ij.1 ij.2)
  choose k2 hk2 using fun ij : Fin n × Fin n => hsingle (M⁻¹ ij.1 ij.2)
  let k : ℕ := Finset.univ.sup (fun ij : Fin n × Fin n => max (k1 ij) (k2 ij))
  refine ⟨k, fun i j => ?_, fun i j => ?_⟩
  · exact hk1 (i, j) k (le_trans (le_max_left _ _) (Finset.le_sup (f := fun ij => max (k1 ij) (k2 ij)) (Finset.mem_univ (i, j))))
  · exact hk2 (i, j) k (le_trans (le_max_right _ _) (Finset.le_sup (f := fun ij => max (k1 ij) (k2 ij)) (Finset.mem_univ (i, j))))

/-- Packaged local data at a single prime `p ∈ S`. -/
structure PadicLocalData (n p Q : ℕ) [Fact p.Prime]
    (Lp : Matrix (Fin n) (Fin n) ℚ_[p]) (ep : Fin n → ℚ) where
  k : ℕ
  N : Matrix (Fin n) (Fin n) ℤ_[p]
  P : Matrix (Fin n) (Fin n) ℤ_[p]
  hNP : N * P = (p : ℤ_[p]) ^ (2 * k) • (1 : Matrix (Fin n) (Fin n) ℤ_[p])
  hN_det_ne : N.det ≠ 0
  hN_val : ((N.det.valuation : ℤ)) = (n * k : ℤ) - ∑ i : Fin n, padicExp p Q (ep i)
  hN_mul_M : ∀ (v : Fin n → ℚ_[p]) (u : Fin n → ℤ_[p]),
    v = (N.map (↑)).mulVec (fun r => (u r : ℚ_[p])) ↔
    (Matrix.diagonal (fun i => (p : ℚ_[p]) ^ (padicExp p Q (ep i))) * Lp).mulVec v =
      (p : ℚ_[p]) ^ k • (fun r => (u r : ℚ_[p]))

/-- Constructs `PadicLocalData` for a unimodular `p`-adic matrix `Lp`. -/
noncomputable def buildPadicLocalData {n : ℕ} (p Q : ℕ) [hp : Fact p.Prime]
    (Lp : Matrix (Fin n) (Fin n) ℚ_[p]) (hLp_det : Lp.det = 1) (ep : Fin n → ℚ) :
    PadicLocalData n p Q Lp ep := by
  let m : Fin n → ℤ := fun i => padicExp p Q (ep i)
  let M : Matrix (Fin n) (Fin n) ℚ_[p] := Matrix.diagonal (fun i => (p : ℚ_[p]) ^ (m i)) * Lp
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hM_det : M.det = (p : ℚ_[p]) ^ (∑ i : Fin n, m i) := by
    simp only [M, Matrix.det_mul, Matrix.det_diagonal, hLp_det, mul_one]
    exact zpow_sum_eq (p : ℚ_[p]) hp_ne Finset.univ m
  have hM_det_ne : M.det ≠ 0 := by
    rw [hM_det]; exact zpow_ne_zero _ hp_ne
  have hclear := exists_padic_clear_matrix p M hM_det_ne
  let k : ℕ := Classical.choose hclear
  have hk := Classical.choose_spec hclear
  let P : Matrix (Fin n) (Fin n) ℤ_[p] :=
    Matrix.of (fun i j => (⟨(p : ℚ_[p]) ^ k * M i j, hk.1 i j⟩ : ℤ_[p]))
  let N : Matrix (Fin n) (Fin n) ℤ_[p] :=
    Matrix.of (fun i j => (⟨(p : ℚ_[p]) ^ k * M⁻¹ i j, hk.2 i j⟩ : ℤ_[p]))
  have hN_map : N.map ((↑) : ℤ_[p] → ℚ_[p]) = (p : ℚ_[p]) ^ k • M⁻¹ := by
    ext i j; rfl
  have hP_map : P.map ((↑) : ℤ_[p] → ℚ_[p]) = (p : ℚ_[p]) ^ k • M := by
    ext i j; rfl
  have hMinv_M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det_ne)
  have hM_Minv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det_ne)
  let coeHom : ℤ_[p] →+* ℚ_[p] :=
    { toFun := (↑)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hNP : N * P = (p : ℤ_[p]) ^ (2 * k) • (1 : Matrix (Fin n) (Fin n) ℤ_[p]) := by
    ext i j
    apply Subtype.ext
    have hmul : ((N * P).map coeHom) i j =
        (((p : ℤ_[p]) ^ (2 * k) • (1 : Matrix (Fin n) (Fin n) ℤ_[p])).map coeHom) i j := by
      rw [Matrix.map_mul]
      have hN_map' : N.map coeHom = (p : ℚ_[p]) ^ k • M⁻¹ := hN_map
      have hP_map' : P.map coeHom = (p : ℚ_[p]) ^ k • M := hP_map
      rw [hN_map', hP_map', Matrix.smul_mul, Matrix.mul_smul, hMinv_M, smul_smul, ← pow_add, ← two_mul]
      by_cases hij : i = j <;> simp [coeHom, hij]
    change coeHom ((N * P) i j) = coeHom (((p : ℤ_[p]) ^ (2 * k) • (1 : Matrix (Fin n) (Fin n) ℤ_[p])) i j)
    simpa [coeHom] using hmul
  have hN_det_coe : (N.det : ℚ_[p]) = (p : ℚ_[p]) ^ ((n * k : ℤ) - ∑ i : Fin n, m i) := by
    have h1 : (N.det : ℚ_[p]) = (N.map ((↑) : ℤ_[p] → ℚ_[p])).det := by
      change coeHom N.det = (coeHom.mapMatrix N).det
      exact coeHom.map_det N
    rw [h1, hN_map, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, hM_det]
    rw [← pow_mul, mul_comm k n, ← zpow_natCast, Ring.inverse_eq_inv', ← zpow_neg, ← zpow_add₀ hp_ne]
    simp [sub_eq_add_neg]
  have hN_det_ne : N.det ≠ 0 := by
    intro h0
    have h0' : (N.det : ℚ_[p]) = 0 := by simp [h0]
    rw [hN_det_coe] at h0'
    exact zpow_ne_zero _ hp_ne h0'
  have hN_val : (N.det.valuation : ℤ) = (n * k : ℤ) - ∑ i : Fin n, m i := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hnorm1 : ‖(N.det : ℚ_[p])‖ = (p : ℝ) ^ (-(N.det.valuation : ℤ)) := by
      rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hN_det_ne]
    have hnorm2 : ‖(N.det : ℚ_[p])‖ = (p : ℝ) ^ (-((n * k : ℤ) - ∑ i : Fin n, m i)) := by
      rw [hN_det_coe, norm_zpow, Padic.norm_p, inv_zpow', zpow_neg]
    have heq := zpow_right_injective₀ (by linarith : (0 : ℝ) < (p : ℝ)) hp1.ne' (hnorm1.symm.trans hnorm2)
    omega
  have hN_mul_M : ∀ (v : Fin n → ℚ_[p]) (u : Fin n → ℤ_[p]),
      v = (N.map (↑)).mulVec (fun r => (u r : ℚ_[p])) ↔
      M.mulVec v = (p : ℚ_[p]) ^ k • (fun r => (u r : ℚ_[p])) := by
    intro v u
    rw [hN_map]
    constructor
    · intro hv
      rw [hv, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM_Minv, Matrix.one_mulVec]
    · intro hMv
      calc
        v = (M⁻¹ * M).mulVec v := by rw [hMinv_M, Matrix.one_mulVec]
        _ = M⁻¹.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = M⁻¹.mulVec ((p : ℚ_[p]) ^ k • (fun r => (u r : ℚ_[p]))) := by rw [hMv]
        _ = ((p : ℚ_[p]) ^ k • M⁻¹).mulVec (fun r => (u r : ℚ_[p])) := by
              rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  exact ⟨k, N, P, hNP, hN_det_ne, hN_val, hN_mul_M⟩

/-! ### Section 2.3: Elementary Bezout CRT and rational-to-integer helper lemmas -/

/-- If `Nat.Coprime p a`, then `‖(a : ℚ_[p])‖ = 1`. -/
lemma padic_norm_nat_of_coprime (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (h : Nat.Coprime p a) :
    ‖(a : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr h

/-- If `q` is prime and `q ∣ x.den` for `x : ℚ`, then `1 < ‖(x : ℚ_[q])‖`. -/
lemma padic_norm_rat_gt_one_of_prime_dvd_den (q : ℕ) [hq : Fact q.Prime] (x : ℚ)
    (hdvd : q ∣ x.den) :
    1 < ‖(x : ℚ_[q])‖ := by
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hndvd_num : ¬ q ∣ x.num.natAbs := by
    intro hnum
    exact hq.out.not_dvd_one (hcop ▸ Nat.dvd_gcd hnum hdvd)
  have hcop_q : Nat.Coprime q x.num.natAbs :=
    hq.out.coprime_iff_not_dvd.mpr hndvd_num
  have hnorm_num : ‖(x.num : ℚ_[q])‖ = 1 := by
    have : ‖(x.num : ℚ_[q])‖ = ‖(x.num.natAbs : ℚ_[q])‖ := by
      rcases Int.natAbs_eq x.num with h | h
      · rw [h]; simp
      · rw [h]; simp
    rw [this]
    exact Padic.norm_natCast_eq_one_iff.mpr hcop_q
  have hnorm_den : ‖(x.den : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, norm_mul, Padic.norm_p]
    have ht_le : ‖((t : ℤ_[q]) : ℚ_[q])‖ ≤ 1 := PadicInt.norm_le_one (t : ℤ_[q])
    have ht_le' : ‖(t : ℚ_[q])‖ ≤ 1 := by simpa using ht_le
    have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    simpa using mul_le_mul_of_nonneg_left ht_le' hq0
  have hden_pos : 0 < ‖(x.den : ℚ_[q])‖ := by
    rw [norm_pos_iff, Nat.cast_ne_zero]
    exact x.den_nz
  have hcast : (x : ℚ_[q]) = (x.num : ℚ_[q]) / (x.den : ℚ_[q]) := by
    rw [Rat.cast_def]
  rw [hcast, norm_div, hnorm_num]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  rw [one_div]
  exact one_lt_inv_iff₀.mpr ⟨hden_pos, lt_of_le_of_lt hnorm_den hinv_lt⟩

/-- Elementary Bezout CRT for a `Finset` of distinct primes with powers `p ^ e p`. -/
lemma int_crt_prime_powers (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, ∀ p ∈ S, ((p ^ e p : ℕ) : ℤ) ∣ (z - c p) := by
  classical
  -- For each `p ∈ S`, define `M p = ∏ q ∈ S.erase p, q ^ e q`, coprime to `p ^ e p`.
  let M : ℕ → ℕ := fun p => ∏ q ∈ S.erase p, q ^ e q
  have hcop : ∀ p ∈ S, Nat.Coprime (p ^ e p) (M p) := by
    intro p hp
    refine Nat.Coprime.prod_right (fun q hq => ?_)
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
    exact ((Nat.coprime_primes (hS p hp) (hS q hqS)).mpr hqp.symm).pow _ _
  -- Bezout coefficient `v p` with `(p ^ e p) * u p + (M p) * v p = 1`.
  let v : ℕ → ℤ := fun p => Nat.gcdB (p ^ e p) (M p)
  let idemp : ℕ → ℤ := fun p => (M p : ℤ) * v p
  refine ⟨∑ q ∈ S, c q * idemp q, fun p hp => ?_⟩
  have hidemp_self : ((p ^ e p : ℕ) : ℤ) ∣ (idemp p - 1) := by
    have hbez : (1 : ℤ) = ((p ^ e p : ℕ) : ℤ) * Nat.gcdA (p ^ e p) (M p) + idemp p := by
      have h1 := Nat.gcd_eq_gcd_ab (p ^ e p) (M p)
      rw [(hcop p hp).gcd_eq_one] at h1
      simpa [idemp] using h1
    refine ⟨-Nat.gcdA (p ^ e p) (M p), ?_⟩
    linarith
  have hidemp_other : ∀ q ∈ S.erase p, ((p ^ e p : ℕ) : ℤ) ∣ idemp q := by
    intro q hq
    have hpq : p ∈ S.erase q := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hp⟩
    have hdvdM : p ^ e p ∣ M q := Finset.dvd_prod_of_mem (fun r => r ^ e r) hpq
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdvdM) (v q)
  have hsplit : (∑ q ∈ S, c q * idemp q) - c p =
      c p * (idemp p - 1) + ∑ q ∈ S.erase p, c q * idemp q := by
    rw [← Finset.add_sum_erase S (fun q => c q * idemp q) hp]
    ring
  rw [hsplit]
  exact dvd_add (dvd_mul_of_dvd_right hidemp_self (c p))
    (Finset.dvd_sum (fun q hq => dvd_mul_of_dvd_right (hidemp_other q hq) (c q)))

/-! ### Section 2.4: Global `ℤ`-sublattice `L'`, CRT index, and normalized basis determinant -/

/-- Master theorem of Module 2:
For any `Q ≥ 2`, the `S`-adic lattice `Λ(Q)` admits a `ℚ`-basis matrix `B` such that:
1. `InSAdicLattice S hS L_p e_p Q y ↔ ∃ z : Fin n → ℤ, y = B.mulVec (fun r => (z r : ℚ))`,
2. For `T = diagonal (Q^(-e_tilde i)) * L_inf` and `B_norm = T * B.map Rat.cast`,
   `1 ≤ |B_norm.det| ≤ ∏ p ∈ S, (p : ℝ) ^ n`. -/
theorem exists_sAdic_basis_and_det_bounds
    {n : ℕ} (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ) (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (Q : ℕ) (hQ : 2 ≤ Q) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) +
        (-(((∑ j : Fin n, e_inf j) + ∑ p ∈ S, ∑ j : Fin n, e_p p j : ℚ) : ℝ)) / (n : ℝ)
    let T : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun i => (Q : ℝ) ^ (-e_tilde i)) * L_inf
    ∃ B : Matrix (Fin n) (Fin n) ℚ,
      (∀ y : Fin n → ℚ,
        InSAdicLattice S hS L_p e_p Q y ↔
          ∃ z : Fin n → ℤ, y = B.mulVec (fun r => (z r : ℚ))) ∧
      1 ≤ |(T * B.map (Rat.cast : ℚ → ℝ)).det| ∧
      |(T * B.map (Rat.cast : ℚ → ℝ)).det| ≤ ∏ p ∈ S, (p : ℝ) ^ n := by
  classical
  intro e_tilde T
  -- Local data at each prime `p ∈ S`
  let loc : ∀ p : {p // p ∈ S},
      @PadicLocalData n p.1 Q ⟨hS p.1 p.2⟩ (@L_p p.1 ⟨hS p.1 p.2⟩) (e_p p.1) := fun p =>
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    buildPadicLocalData p.1 Q (L_p p.1) (hL_p_det p.1 p.2) (e_p p.1)
  let kVal : ℕ → ℕ := fun p =>
    if hp : p ∈ S then
      letI : Fact p.Prime := ⟨hS p hp⟩
      (loc ⟨p, hp⟩).k
    else 0
  have hkVal_eq : ∀ p : {p // p ∈ S},
      letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      kVal p.1 = (loc p).k := fun p => by
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    change (if hp : p.1 ∈ S then (loc ⟨p.1, hp⟩).k else 0) = (loc p).k
    rw [dif_pos p.2]
  let A : ℕ := ∏ p ∈ S, p ^ kVal p
  have hA_pos : 0 < A :=
    Finset.prod_pos (fun p hp => pow_pos (hS p hp).pos _)
  have hA_primes : ∀ q : ℕ, q.Prime → q ∣ A → q ∈ S := by
    intro q hq hdvd
    obtain ⟨p, hpS, hp_dvd⟩ := hq.prime.exists_mem_finset_dvd hdvd
    have hqp : q ∣ p := hq.prime.dvd_of_dvd_pow hp_dvd
    have heq : q = p := ((Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp)
    exact heq ▸ hpS
  -- Integral sublattice `L' ≤ (Fin n → ℤ)`
  let L' : Submodule ℤ (Fin n → ℤ) :=
    { carrier := { z : Fin n → ℤ | ∀ p : {p // p ∈ S},
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        (fun r => (z r : ℤ_[p.1])) ∈ LinearMap.range (loc p).N.mulVecLin }
      add_mem' := fun {x y} hx hy p => by
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        have hadd : (fun r => ((x + y) r : ℤ_[p.1])) =
            (fun r => (x r : ℤ_[p.1])) + (fun r => (y r : ℤ_[p.1])) := by ext r; simp
        rw [hadd]
        exact Submodule.add_mem _ (hx p) (hy p)
      zero_mem' := fun p => by
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        exact Submodule.zero_mem _
      smul_mem' := fun c {x} hx p => by
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        have hsmul : (fun r => ((c • x) r : ℤ_[p.1])) =
            (c : ℤ_[p.1]) • (fun r => (x r : ℤ_[p.1])) := by ext r; simp
        rw [hsmul]
        exact Submodule.smul_mem _ (c : ℤ_[p.1]) (hx p) }
  -- Step 1: `A^2 • ⊤ ⊆ L'`
  have hA2_mem : ∀ x : Fin n → ℤ, ((A ^ 2 : ℕ) : ℤ) • x ∈ L' := by
    intro x p
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    have hdvdA : p.1 ^ kVal p.1 ∣ A := Finset.dvd_prod_of_mem (fun q => q ^ kVal q) p.2
    have hdvdA2 : p.1 ^ (2 * (loc p).k) ∣ A ^ 2 := by
      rw [← hkVal_eq p, mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd hdvdA 2
    obtain ⟨t, ht⟩ := hdvdA2
    refine ⟨(loc p).P.mulVec (fun r => ((t : ℤ_[p.1]) * (x r : ℤ_[p.1]))), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (loc p).hNP, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    ext r
    simp [ht, mul_assoc]
  -- Step 2: CRT isomorphism `((Fin n → ℤ) ⧸ L') ≃ₗ[ℤ] ∀ p : S, (Fin n → ℤ_[p]) ⧸ range(N_p)`
  let Target := ∀ p : {p // p ∈ S},
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    (Fin n → ℤ_[p.1]) ⧸ LinearMap.range (loc p).N.mulVecLin
  let Φ_add : (Fin n → ℤ) →+ Target :=
    { toFun := fun z p =>
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        Submodule.Quotient.mk (fun r => (z r : ℤ_[p.1]))
      map_zero' := by
        ext p; letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        have h0 : (fun r : Fin n => (0 : ℤ_[p.1])) = 0 := rfl
        change Submodule.Quotient.mk (fun r : Fin n => (0 : ℤ_[p.1])) = 0
        rw [h0, Submodule.Quotient.mk_zero]
      map_add' := fun x y => by
        ext p; letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        have : (fun r => ((x + y) r : ℤ_[p.1])) =
            (fun r => (x r : ℤ_[p.1])) + (fun r => (y r : ℤ_[p.1])) := by ext r; simp
        rw [this, Submodule.Quotient.mk_add]
        rfl }
  let Φ : (Fin n → ℤ) →ₗ[ℤ] Target := Φ_add.toIntLinearMap
  have hΦ_ker : LinearMap.ker Φ = L' := by
    ext z
    simp only [LinearMap.mem_ker, Φ, AddMonoidHom.coe_toIntLinearMap, Φ_add,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · intro hz p
      letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun hz p)
    · intro hz
      funext p
      letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hz p)
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    -- Lift each `y p` to a representative `w p : Fin n → ℤ_[p]`
    have hlift : ∀ p : {p // p ∈ S},
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        ∃ w : Fin n → ℤ_[p.1], Submodule.Quotient.mk w = y p := fun p => by
      haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      exact Submodule.Quotient.mk_surjective _ (y p)
    choose w hw using hlift
    -- Approximate each `w p r` modulo `p^(2 k_p)` by an integer `c p r`
    have happrox : ∀ (p : {p // p ∈ S}) (r : Fin n),
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        ∃ c : ℤ, ((p.1 : ℤ_[p.1]) ^ (2 * (loc p).k)) ∣ (w p r - (c : ℤ_[p.1])) := fun p r => by
      haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      obtain ⟨c, hc⟩ := ZMod.ringHom_surjective (Int.castRingHom (ZMod (p.1 ^ (2 * (loc p).k))))
        (PadicInt.toZModPow (2 * (loc p).k) (w p r))
      refine ⟨c, ?_⟩
      have hmem : (w p r - (c : ℤ_[p.1])) ∈
          RingHom.ker (PadicInt.toZModPow (2 * (loc p).k) : ℤ_[p.1] →+* ZMod (p.1 ^ (2 * (loc p).k))) := by
        rw [RingHom.mem_ker, map_sub]
        have hc' : (PadicInt.toZModPow (2 * (loc p).k)) (c : ℤ_[p.1]) =
            (PadicInt.toZModPow (2 * (loc p).k)) (w p r) := by
          simpa using hc
        rw [hc', sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
      exact hmem
    choose c hc using happrox
    -- Combine across `p ∈ S` for each coordinate `r : Fin n` via Bezout CRT
    let cExt : Fin n → ℕ → ℤ := fun r p => if hp : p ∈ S then c ⟨p, hp⟩ r else 0
    have hcrt : ∀ r : Fin n, ∃ zr : ℤ, ∀ p ∈ S, ((p ^ (2 * kVal p) : ℕ) : ℤ) ∣ (zr - cExt r p) :=
      fun r => int_crt_prime_powers S hS (fun p => 2 * kVal p) (cExt r)
    choose z hz using hcrt
    refine ⟨z, ?_⟩
    funext p
    haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    rw [← hw p]
    change Submodule.Quotient.mk (fun r => (z r : ℤ_[p.1])) = Submodule.Quotient.mk (w p)
    rw [Submodule.Quotient.eq]
    -- Show `(fun r => (z r : ℤ_[p.1])) - w p` is divisible by `p^(2 * k_p)`, hence in `range N_p`
    have hdiv : ∀ r : Fin n, ∃ t : ℤ_[p.1], (z r : ℤ_[p.1]) - w p r = (p.1 : ℤ_[p.1]) ^ (2 * (loc p).k) * t := by
      intro r
      obtain ⟨q1, hq1⟩ := hz r p.1 p.2
      have hk : kVal p.1 = (loc p).k := hkVal_eq p
      have hcExt : cExt r p.1 = c p r := dif_pos p.2
      rw [hk, hcExt] at hq1
      obtain ⟨q2, hq2⟩ := hc p r
      refine ⟨(q1 : ℤ_[p.1]) - q2, ?_⟩
      have hq1' : (z r : ℤ_[p.1]) - (c p r : ℤ_[p.1]) = (p.1 : ℤ_[p.1]) ^ (2 * (loc p).k) * (q1 : ℤ_[p.1]) := by
        exact_mod_cast hq1
      calc
        (z r : ℤ_[p.1]) - w p r = ((z r : ℤ_[p.1]) - (c p r : ℤ_[p.1])) - (w p r - (c p r : ℤ_[p.1])) := by ring
        _ = (p.1 : ℤ_[p.1]) ^ (2 * (loc p).k) * (q1 : ℤ_[p.1]) - (p.1 : ℤ_[p.1]) ^ (2 * (loc p).k) * q2 := by
              rw [hq1', hq2]
        _ = (p.1 : ℤ_[p.1]) ^ (2 * (loc p).k) * ((q1 : ℤ_[p.1]) - q2) := by ring
    choose t ht using hdiv
    refine ⟨(loc p).P.mulVec t, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (loc p).hNP, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext r
    simpa [Pi.sub_apply] using (ht r).symm
  -- Step 3: Exact cardinality of `(Fin n → ℤ) ⧸ L'`
  let eCRT : ((Fin n → ℤ) ⧸ L') ≃ₗ[ℤ] Target :=
    (Submodule.quotEquivOfEq L' (LinearMap.ker Φ) hΦ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj)
  have hcard_L' : Nat.card ((Fin n → ℤ) ⧸ L') =
      ∏ p : {p // p ∈ S},
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        p.1 ^ (loc p).N.det.valuation := by
    rw [Nat.card_congr eCRT.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    exact padicInt_quotient_card_eq_pow_valuation p.1 (loc p).N (loc p).hN_det_ne
  -- Step 4: Basis matrix `B'` of `L'` over `ℤ`, scaled to `B = A⁻¹ • B'` over `ℚ`
  obtain ⟨B', hB'_range, hB'_det⟩ :=
    int_quotient_card_eq_det L' ((A ^ 2 : ℕ) : ℤ) (by positivity) hA2_mem
  let B : Matrix (Fin n) (Fin n) ℚ := (A : ℚ)⁻¹ • B'.map (Int.cast : ℤ → ℚ)
  -- Step 5: Exact equivalence `InSAdicLattice ↔ ∃ z : Fin n → ℤ, y = B.mulVec z`
  have hmem_iff : ∀ y : Fin n → ℚ,
      InSAdicLattice S hS L_p e_p Q y ↔ ∃ z : Fin n → ℤ, y = B.mulVec (fun r => (z r : ℚ)) := by
    intro y
    have hA_ne_Q : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
    have hA_split : ∀ p : {p // p ∈ S},
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        ∃ Ap : ℕ, A = p.1 ^ (loc p).k * Ap ∧ Nat.Coprime p.1 Ap := by
      intro p
      letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      refine ⟨∏ q ∈ S.erase p.1, q ^ kVal q, ?_, ?_⟩
      · have hk : kVal p.1 = (loc p).k := hkVal_eq p
        rw [← hk]
        exact (Finset.mul_prod_erase S (fun q => q ^ kVal q) p.2).symm
      · refine Nat.Coprime.prod_right (fun q hq => ?_)
        have hqp : q ≠ p.1 := (Finset.mem_erase.mp hq).1
        have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
        exact ((Nat.coprime_primes (hS p.1 p.2) (hS q hqS)).mpr hqp.symm).pow_right _
    constructor
    · rintro ⟨⟨d, hd_pos, hd_primes, hd_int⟩, hpadic⟩
      -- Show `A * y r` is an integer for every `r` and `A • y ∈ L'`
      have hAy_padic : ∀ (p : {p // p ∈ S}),
          letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
          ∃ u : Fin n → ℤ_[p.1],
            (fun r => (A : ℚ_[p.1]) * (y r : ℚ_[p.1])) = ((loc p).N.map (↑)).mulVec (fun r => (u r : ℚ_[p.1])) := by
        intro p
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        obtain ⟨Ap, hAp, _⟩ := hA_split p
        have hMy_le : ∀ i : Fin n,
            ‖((Matrix.diagonal (fun j => (p.1 : ℚ_[p.1]) ^ (padicExp p.1 Q (e_p p.1 j))) * L_p p.1).mulVec
              (fun r => (y r : ℚ_[p.1]))) i‖ ≤ 1 := by
          intro i
          have h1 := hpadic p.1 p.2 i
          rw [padic_norm_le_rpow_iff p.1 Q hQ (e_p p.1 i)] at h1
          rw [← Matrix.mulVec_mulVec]
          simpa [Matrix.mulVec_diagonal] using h1
        let u : Fin n → ℤ_[p.1] := fun i =>
          (Ap : ℤ_[p.1]) * ⟨((Matrix.diagonal (fun j => (p.1 : ℚ_[p.1]) ^ (padicExp p.1 Q (e_p p.1 j))) * L_p p.1).mulVec
            (fun r => (y r : ℚ_[p.1]))) i, hMy_le i⟩
        refine ⟨u, ?_⟩
        rw [(loc p).hN_mul_M]
        have hscale : (fun r => (A : ℚ_[p.1]) * (y r : ℚ_[p.1])) = (A : ℚ_[p.1]) • (fun r => (y r : ℚ_[p.1])) := by
          ext r; simp
        rw [hscale, Matrix.mulVec_smul]
        ext i
        let coeHom : ℤ_[p.1] →+* ℚ_[p.1] :=
          { toFun := (↑), map_one' := rfl, map_mul' := fun _ _ => rfl,
            map_zero' := rfl, map_add' := fun _ _ => rfl }
        simp only [Pi.smul_apply, smul_eq_mul]
        change _ = (p.1 : ℚ_[p.1]) ^ (loc p).k * coeHom (u i)
        let vi : ℤ_[p.1] := ⟨((Matrix.diagonal (fun j => (p.1 : ℚ_[p.1]) ^ (padicExp p.1 Q (e_p p.1 j))) * L_p p.1).mulVec (fun r => (y r : ℚ_[p.1]))) i, hMy_le i⟩
        have hui : u i = (Ap : ℤ_[p.1]) * vi := rfl
        have hcoe_vi : coeHom vi = ((Matrix.diagonal (fun j => (p.1 : ℚ_[p.1]) ^ (padicExp p.1 Q (e_p p.1 j))) * L_p p.1).mulVec (fun r => (y r : ℚ_[p.1]))) i := rfl
        rw [hui, coeHom.map_mul, map_natCast, hcoe_vi, hAp, Nat.cast_mul, Nat.cast_pow]
        ring
      -- Hence every coordinate `A * y r` has denominator `1`
      have hAy_int : ∀ r : Fin n, ∃ w : ℤ, (A : ℚ) * y r = (w : ℚ) := by
        intro r
        by_contra hnot
        have hden_ne : ((A : ℚ) * y r).den ≠ 1 := by
          intro h1
          refine hnot ⟨((A : ℚ) * y r).num, ?_⟩
          rw [← Rat.num_div_den ((A : ℚ) * y r), h1]; simp
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hden_ne
        have hqS : q ∈ S := by
          obtain ⟨z0, hz0⟩ := hd_int r
          have hdz : (d : ℚ) * ((A : ℚ) * y r) = ((A : ℤ) * z0 : ℤ) := by
            push_cast; rw [← hz0]; ring
          have hdvd_d : ((A : ℚ) * y r).den ∣ d := by
            let vq := (A : ℚ) * y r
            have hvq_eq : vq * (vq.den : ℚ) = (vq.num : ℚ) := Rat.mul_den_eq_num vq
            have hmul_int : (d : ℤ) * vq.num = ((A : ℤ) * z0) * (vq.den : ℤ) := by
              have h1 : ((d : ℤ) * vq.num : ℚ) = (((A : ℤ) * z0) * (vq.den : ℤ) : ℚ) := by
                push_cast
                calc
                  (d : ℚ) * (vq.num : ℚ) = (d : ℚ) * (vq * (vq.den : ℚ)) := by rw [hvq_eq]
                  _ = ((d : ℚ) * vq) * (vq.den : ℚ) := by ring
                  _ = ((A : ℤ) * z0 : ℤ) * (vq.den : ℚ) := by rw [hdz]
                  _ = ((A : ℤ) * z0 : ℚ) * (vq.den : ℚ) := by push_cast; rfl
              exact_mod_cast h1
            have hdvd_prod : vq.den ∣ d * vq.num.natAbs := by
              have hnat : (vq.den : ℤ) ∣ (d : ℤ) * vq.num := ⟨(A : ℤ) * z0, by linarith⟩
              exact Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_mul] using Int.dvd_natAbs.mpr hnat)
            exact vq.reduced.symm.dvd_of_dvd_mul_right hdvd_prod
          exact hd_primes q hq_prime (dvd_trans hq_dvd hdvd_d)
        letI : Fact q.Prime := ⟨hq_prime⟩
        obtain ⟨u, hu⟩ := hAy_padic ⟨q, hqS⟩
        have hnorm_le : ‖(((A : ℚ) * y r : ℚ) : ℚ_[q])‖ ≤ 1 := by
          have hr := congrFun hu r
          have hcast := padicInt_mulVec_coe (loc ⟨q, hqS⟩).N u r
          have hcast0 : (((A : ℚ) * y r : ℚ) : ℚ_[q]) = (A : ℚ_[q]) * (y r : ℚ_[q]) := by
            push_cast; rfl
          rw [hcast0, hr, hcast]
          exact PadicInt.norm_le_one _
        exact not_lt_of_ge hnorm_le (padic_norm_rat_gt_one_of_prime_dvd_den q ((A : ℚ) * y r) hq_dvd)
      choose w hw using hAy_int
      have hw_mem : w ∈ L' := by
        intro p
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        obtain ⟨u, hu⟩ := hAy_padic p
        refine ⟨u, ?_⟩
        ext r
        apply Subtype.ext
        have h1 := congrFun hu r
        have h2 : ((w r : ℤ) : ℚ_[p.1]) = (A : ℚ_[p.1]) * (y r : ℚ_[p.1]) := by
          have h2q : (w r : ℚ) = (A : ℚ) * y r := (hw r).symm
          have := congrArg (Rat.cast : ℚ → ℚ_[p.1]) h2q
          simpa using this
        have hcast := padicInt_mulVec_coe (loc p).N u r
        change (((loc p).N.mulVec u r : ℤ_[p.1]) : ℚ_[p.1]) = (w r : ℚ_[p.1])
        rw [← hcast, ← h1, h2]
      rw [← hB'_range] at hw_mem
      obtain ⟨z, hz⟩ := hw_mem
      refine ⟨z, ?_⟩
      ext r
      have hr : (A : ℚ) * y r = (B'.mulVec z r : ℚ) := by
        rw [hw r, ← hz]; rfl
      have hBmul : B.mulVec (fun s => (z s : ℚ)) r = (A : ℚ)⁻¹ * (B'.mulVec z r : ℚ) := by
        simp [B, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hBmul, ← hr, inv_mul_cancel_left₀ hA_ne_Q]
    · rintro ⟨z, rfl⟩
      have hw_mem : B'.mulVec z ∈ L' := by
        rw [← hB'_range]; exact ⟨z, rfl⟩
      constructor
      · refine ⟨A, hA_pos, hA_primes, fun r => ⟨B'.mulVec z r, ?_⟩⟩
        have hBmul : B.mulVec (fun s => (z s : ℚ)) r = (A : ℚ)⁻¹ * (B'.mulVec z r : ℚ) := by
          simp [B, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hBmul, mul_inv_cancel_left₀ hA_ne_Q]
      · intro p hp
        letI : Fact p.Prime := ⟨hS p hp⟩
        obtain ⟨u, hu⟩ := hw_mem ⟨p, hp⟩
        obtain ⟨Ap, hAp, hAp_cop⟩ := hA_split ⟨p, hp⟩
        have hcast_eq : (fun r => ((B'.mulVec z r : ℤ) : ℚ_[p])) =
            ((loc ⟨p, hp⟩).N.map (↑)).mulVec (fun r => (u r : ℚ_[p])) := by
          ext r
          have h1 := congrArg (fun v => (v r : ℚ_[p])) hu
          have hcast := padicInt_mulVec_coe (loc ⟨p, hp⟩).N u r
          rw [hcast]
          exact h1.symm
        have hM_B' := ((loc ⟨p, hp⟩).hN_mul_M _ u).mp hcast_eq
        intro i
        rw [padic_norm_le_rpow_iff p Q hQ (e_p p i)]
        have hvec_eq : (fun r => (B.mulVec (fun s => (z s : ℚ)) r : ℚ_[p])) =
            (A : ℚ_[p])⁻¹ • (fun r => ((B'.mulVec z r : ℤ) : ℚ_[p])) := by
          ext r
          have hBmul : B.mulVec (fun s => (z s : ℚ)) r = (A : ℚ)⁻¹ * (B'.mulVec z r : ℚ) := by
            simp [B, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          rw [hBmul]; simp
        have hM_y : ((Matrix.diagonal (fun j => (p : ℚ_[p]) ^ (padicExp p Q (e_p p j))) * L_p p).mulVec
            (fun r => (B.mulVec (fun s => (z s : ℚ)) r : ℚ_[p]))) i =
            (Ap : ℚ_[p])⁻¹ * (u i : ℚ_[p]) := by
          rw [hvec_eq, Matrix.mulVec_smul, hM_B']
          simp only [Pi.smul_apply, smul_eq_mul, hAp, Nat.cast_mul, Nat.cast_pow]
          have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).ne_zero
          have hpk_ne : (p : ℚ_[p]) ^ (loc ⟨p, hp⟩).k ≠ 0 := pow_ne_zero _ hp_ne
          rw [mul_inv, mul_comm ((p : ℚ_[p]) ^ _ )⁻¹, mul_assoc, inv_mul_cancel_left₀ hpk_ne]
        have hnorm_Ap : ‖(Ap : ℚ_[p])‖ = 1 := padic_norm_nat_of_coprime p hAp_cop
        have hnorm_le : ‖((Matrix.diagonal (fun j => (p : ℚ_[p]) ^ (padicExp p Q (e_p p j))) * L_p p).mulVec
            (fun r => (B.mulVec (fun s => (z s : ℚ)) r : ℚ_[p]))) i‖ ≤ 1 := by
          rw [hM_y, norm_mul, norm_inv, hnorm_Ap, inv_one, one_mul]
          exact PadicInt.norm_le_one (u i)
        rw [← Matrix.mulVec_mulVec] at hnorm_le
        simpa [Matrix.mulVec_diagonal] using hnorm_le
  -- Step 6: Determinant computation `1 ≤ |(T * B.map Rat.cast).det| ≤ ∏ p ∈ S, p^n`
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hsum_tilde : ∑ i : Fin n, e_tilde i = - ∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [e_tilde, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hn0]
    ring
  have hT_det : T.det = ∏ p ∈ S, ∏ i : Fin n, (Q : ℝ) ^ (e_p p i : ℝ) := by
    simp only [T, Matrix.det_mul, Matrix.det_diagonal, hL_inf_det, mul_one]
    rw [← Real.rpow_sum_of_pos hQ0, Finset.sum_neg_distrib, hsum_tilde, neg_neg]
    rw [Real.rpow_sum_of_pos hQ0]
    refine Finset.prod_congr rfl (fun p _ => Real.rpow_sum_of_pos hQ0 _ _)
  have hT_det_pos : 0 < T.det := by
    rw [hT_det]
    exact Finset.prod_pos (fun p _ => Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos hQ0 _))
  have hB'_det_real : |(B'.det : ℝ)| =
      (A : ℝ) ^ n * ∏ p ∈ S, ∏ i : Fin n, (p : ℝ) ^ (-(padicExp p Q (e_p p i))) := by
    have h1 : |(B'.det : ℝ)| = ((B'.det.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h1, ← hB'_det, hcard_L', Nat.cast_prod]
    have hA_pow : (A : ℝ) ^ n = ∏ p : {p // p ∈ S},
        letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        (p.1 : ℝ) ^ (n * (loc p).k) := by
      simp only [A, Nat.cast_prod, Nat.cast_pow]
      rw [← Finset.prod_pow, ← Finset.prod_attach S (fun p => ((p : ℝ) ^ kVal p) ^ n), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      have hk : kVal p.1 = (loc p).k := hkVal_eq p
      rw [hk, ← pow_mul, mul_comm]
    rw [hA_pow, ← Finset.prod_attach S (fun p => ∏ i : Fin n, (p : ℝ) ^ (-(padicExp p Q (e_p p i)))),
      ← Finset.univ_eq_attach, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hS p.1 p.2).pos
    rw [Nat.cast_pow, ← zpow_natCast, (loc p).hN_val]
    rw [← zpow_natCast, zpow_sum_eq (p.1 : ℝ) hp0.ne', ← zpow_add₀ hp0.ne']
    congr 1
    simp [Nat.cast_mul, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hB_det_real : |(B.map (Rat.cast : ℚ → ℝ)).det| =
      ∏ p ∈ S, ∏ i : Fin n, (p : ℝ) ^ (-(padicExp p Q (e_p p i))) := by
    have hmap : B.map (Rat.cast : ℚ → ℝ) = (A : ℝ)⁻¹ • B'.map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [B]
    have hA_ne_R : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
    rw [hmap, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_inv,
      abs_of_pos (Nat.cast_pos.mpr hA_pos)]
    have hcast_det : (B'.map (Int.cast : ℤ → ℝ)).det = (B'.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det B').symm
    rw [hcast_det, hB'_det_real, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hA_ne_R), one_mul]
  have hNorm_det : |(T * B.map (Rat.cast : ℚ → ℝ)).det| =
      ∏ p ∈ S, ∏ i : Fin n, ((Q : ℝ) ^ (e_p p i : ℝ) * (p : ℝ) ^ (-(padicExp p Q (e_p p i)))) := by
    rw [Matrix.det_mul, abs_mul, abs_of_pos hT_det_pos, hT_det, hB_det_real,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p _ => (Finset.prod_mul_distrib).symm)
  -- Pointwise bounds `1 ≤ Q^{e_{i,p}} * p^{-m_{i,p}} ≤ p`
  have hfactor : ∀ p ∈ S, ∀ i : Fin n,
      1 ≤ (Q : ℝ) ^ (e_p p i : ℝ) * (p : ℝ) ^ (-(padicExp p Q (e_p p i))) ∧
      (Q : ℝ) ^ (e_p p i : ℝ) * (p : ℝ) ^ (-(padicExp p Q (e_p p i))) ≤ (p : ℝ) := by
    intro p hp i
    haveI : Fact p.Prime := ⟨hS p hp⟩
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS p hp).pos
    obtain ⟨hle, hlt⟩ := padicExp_bounds p Q hQ (e_p p i)
    set m := padicExp p Q (e_p p i)
    constructor
    · calc
        (1 : ℝ) = (p : ℝ) ^ m * (p : ℝ) ^ (-m) := by
          rw [← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero]
        _ ≤ (Q : ℝ) ^ (e_p p i : ℝ) * (p : ℝ) ^ (-m) :=
          mul_le_mul_of_nonneg_right hle (zpow_nonneg hp0.le _)
    · calc
        (Q : ℝ) ^ (e_p p i : ℝ) * (p : ℝ) ^ (-m)
            ≤ (p : ℝ) ^ (m + 1) * (p : ℝ) ^ (-m) :=
              mul_le_mul_of_nonneg_right hlt.le (zpow_nonneg hp0.le _)
        _ = (p : ℝ) := by
              rw [← zpow_add₀ hp0.ne']; ring_nf; simp
  refine ⟨B, hmem_iff, ?_, ?_⟩
  · rw [hNorm_det]
    refine Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl (fun p hp => ?_)
    exact Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl
      (fun i _ => (hfactor p hp i).1)
  · rw [hNorm_det]
    refine Finset.prod_le_prod (fun p hp =>
      Finset.prod_nonneg (fun i _ => le_trans zero_le_one (hfactor p hp i).1)) (fun p hp => ?_)
    calc
      (∏ i : Fin n, (Q : ℝ) ^ (e_p p i : ℝ) * (p : ℝ) ^ (-(padicExp p Q (e_p p i))))
          ≤ ∏ _i : Fin n, (p : ℝ) :=
            Finset.prod_le_prod (fun i _ => le_trans zero_le_one (hfactor p hp i).1)
              (fun i _ => (hfactor p hp i).2)
      _ = (p : ℝ) ^ n := by simp

/-! ===== M3_HermiteKZ.lean ===== -/

/-! ### Section 3.1: Euclidean norm and invertibility helpers -/

/-- Explicit Euclidean norm on `Fin m → ℝ` (avoids `WithLp` coercions with `Matrix.mulVec`). -/
noncomputable def euclidNorm {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, (x i) ^ 2)

lemma euclidNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq {m : ℕ} (x : Fin m → ℝ) :
    (euclidNorm x) ^ 2 = ∑ i : Fin m, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))

lemma euclidNorm_eq_zero {m : ℕ} {x : Fin m → ℝ} :
    euclidNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin m, (x i) ^ 2 = 0 := by
      rw [← euclidNorm_sq, h, zero_pow two_ne_zero]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)), (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hsq
    ext i
    exact sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))
  · rintro rfl
    simp [euclidNorm]

lemma euclidNorm_pos {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < euclidNorm x :=
  lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm (mt euclidNorm_eq_zero.mp hx))

lemma abs_le_euclidNorm {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    |x i| ≤ euclidNorm x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

lemma euclidNorm_smul {m : ℕ} (c : ℝ) (x : Fin m → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  unfold euclidNorm
  have hsum : (∑ i : Fin m, ((c • x) i) ^ 2) = c ^ 2 * ∑ i : Fin m, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma euclidNorm_cons_sq {m : ℕ} (a : ℝ) (v : Fin m → ℝ) :
    (euclidNorm (Fin.cons a v)) ^ 2 = a ^ 2 + (euclidNorm v) ^ 2 := by
  rw [euclidNorm_sq, euclidNorm_sq, Fin.sum_univ_succ]
  simp

/-- Over an integral domain, a matrix with nonzero determinant maps nonzero vectors to nonzero vectors. -/
lemma mulVec_ne_zero_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} {A : Matrix (Fin m) (Fin m) R} (hA : A.det ≠ 0) {x : Fin m → R} (hx : x ≠ 0) :
    A.mulVec x ≠ 0 := by
  intro h0
  apply hx
  have h1 : (A.adjugate * A).mulVec x = 0 := by
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  ext i
  have hi : A.det * x i = 0 := congrFun h1 i
  exact (mul_eq_zero.mp hi).resolve_left hA

/-- Coordinate bound for an invertible real matrix: `|z i| ≤ (∑ r, ∑ j, |B⁻¹ r j|) * euclidNorm (B.mulVec z)`. -/
lemma abs_coord_le_of_mulVec {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0)
    (z : Fin m → ℝ) (i : Fin m) :
    |z i| ≤ (∑ r : Fin m, ∑ j : Fin m, |B⁻¹ r j|) * euclidNorm (B.mulVec z) := by
  have hinv : B⁻¹.mulVec (B.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
  have hi : |z i| ≤ (∑ j : Fin m, |B⁻¹ i j|) * euclidNorm (B.mulVec z) := by
    conv_lhs => rw [← hinv]
    calc
      |(B⁻¹.mulVec (B.mulVec z)) i|
          = |∑ j : Fin m, B⁻¹ i j * (B.mulVec z) j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin m, |B⁻¹ i j * (B.mulVec z) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |B⁻¹ i j| * |(B.mulVec z) j| := by
            refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j : Fin m, |B⁻¹ i j| * euclidNorm (B.mulVec z) := by
            refine Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (abs_le_euclidNorm (B.mulVec z) j) (abs_nonneg _))
      _ = (∑ j : Fin m, |B⁻¹ i j|) * euclidNorm (B.mulVec z) := (Finset.sum_mul _ _ _).symm
  have hsum_le : (∑ j : Fin m, |B⁻¹ i j|) ≤ ∑ r : Fin m, ∑ j : Fin m, |B⁻¹ r j| :=
    Finset.single_le_sum (f := fun r => ∑ j : Fin m, |B⁻¹ r j|)
      (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i)
  exact le_trans hi (mul_le_mul_of_nonneg_right hsum_le (euclidNorm_nonneg _))

/-! ### Section 3.2: Unimodular column extension over `ℤ` -/

/-- Any primitive integer vector `z : Fin (k + 1) → ℤ` extends to a unimodular matrix
`U ∈ GL_{k+1}(ℤ)` (`|U.det| = 1`) whose first column is `z`. -/
lemma exists_unimodular_first_col :
    ∀ (k : ℕ) (z : Fin (k + 1) → ℤ),
      (∀ d : ℕ, (∀ i : Fin (k + 1), (d : ℤ) ∣ z i) → d = 1) →
      ∃ U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
        |U.det| = 1 ∧ (fun i => U i 0) = z
  | 0, z, hprim => by
    have hd : (z 0).natAbs = 1 := by
      apply hprim (z 0).natAbs
      intro i
      fin_cases i
      exact Int.natAbs_dvd.mpr dvd_rfl
    have habs : |z 0| = 1 := by
      have h1 := Int.natAbs_eq (z 0)
      rw [hd] at h1
      rcases h1 with h1 | h1 <;> simp [h1]
    refine ⟨Matrix.of (fun _ _ => z 0), ?_, ?_⟩
    · simp [habs]
    · ext i; fin_cases i; rfl
  | k + 1, z, hprim => by
    let zTail : Fin (k + 1) → ℤ := fun i => z i.succ
    let g : ℕ := Finset.univ.gcd (fun i : Fin (k + 1) => (zTail i).natAbs)
    by_cases hg0 : g = 0
    · -- Tail is identically zero, so `|z 0| = 1`
      have htail0 : ∀ i : Fin (k + 1), z i.succ = 0 := by
        intro i
        have hnat : (zTail i).natAbs = 0 :=
          (Finset.gcd_eq_zero_iff.mp hg0) i (Finset.mem_univ i)
        exact Int.natAbs_eq_zero.mp hnat
      have hz0_nat : (z 0).natAbs = 1 := by
        apply hprim (z 0).natAbs
        intro i
        refine Fin.cases ?_ ?_ i
        · exact Int.natAbs_dvd.mpr dvd_rfl
        · intro j; rw [htail0 j]; exact dvd_zero _
      have hz0_abs : |z 0| = 1 := by
        have h1 := Int.natAbs_eq (z 0)
        rw [hz0_nat] at h1
        rcases h1 with h1 | h1 <;> simp [h1]
      let U : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
        Matrix.diagonal (Fin.cons (z 0) (fun _ : Fin (k + 1) => (1 : ℤ)))
      refine ⟨U, ?_, ?_⟩
      · simp [U, Matrix.det_diagonal, Fin.prod_univ_succ, hz0_abs]
      · ext i
        refine Fin.cases ?_ ?_ i
        · simp [U]
        · intro j
          simp [U, htail0 j]
    · -- `g > 0`: divide tail by `g`, apply IH, then multiply by a 2×2 Bezout matrix
      have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
      have hg_dvd : ∀ i : Fin (k + 1), (g : ℤ) ∣ zTail i := fun i =>
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
      let y : Fin (k + 1) → ℤ := fun i => zTail i / (g : ℤ)
      have hgy : ∀ i : Fin (k + 1), (g : ℤ) * y i = zTail i := fun i =>
        Int.mul_ediv_cancel' (hg_dvd i)
      have hy_prim : ∀ d : ℕ, (∀ i : Fin (k + 1), (d : ℤ) ∣ y i) → d = 1 := by
        intro d hd
        have hgd : g * d ∣ g := by
          refine Finset.dvd_gcd (fun i _ => ?_)
          obtain ⟨q, hq⟩ := hd i
          have hmul : zTail i = ((g * d : ℕ) : ℤ) * q := by
            rw [← hgy i, hq]; push_cast; ring
          have hdvd_int : ((g * d : ℕ) : ℤ) ∣ zTail i := ⟨q, hmul⟩
          exact Int.natCast_dvd.mp hdvd_int
        obtain ⟨t, ht⟩ := hgd
        have ht1 : d * t = 1 := by
          have : g * (d * t) = g * 1 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hg_pos this
        exact Nat.eq_one_of_mul_eq_one_right ht1
      obtain ⟨V, hV_det, hV_col⟩ := exists_unimodular_first_col k y hy_prim
      -- Bezout identity `z 0 * a + g * b = 1`
      have hgcd_one : Int.gcd (z 0) (g : ℤ) = 1 := by
        apply hprim (Int.gcd (z 0) (g : ℤ))
        intro i
        refine Fin.cases ?_ ?_ i
        · exact Int.gcd_dvd_left (z 0) (g : ℤ)
        · intro j
          exact dvd_trans (Int.gcd_dvd_right (z 0) (g : ℤ)) (hg_dvd j)
      let a : ℤ := Int.gcdA (z 0) (g : ℤ)
      let b : ℤ := Int.gcdB (z 0) (g : ℤ)
      have hbez : z 0 * a + (g : ℤ) * b = 1 := by
        have h1 := Int.gcd_eq_gcd_ab (z 0) (g : ℤ)
        rw [hgcd_one] at h1
        simpa [a, b] using h1.symm
      -- `A = diag(1, V)` with `A.det = V.det`
      let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
        Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0))
          (fun i => Fin.cons 0 (fun j => V i j)))
      have hA_det : A.det = V.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have htail : (∑ j : Fin (k + 1),
            (-1 : ℤ) ^ (j.succ : ℕ) * A 0 j.succ * (A.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          simp [A]
        rw [htail, add_zero]
        have hsub : A.submatrix Fin.succ Fin.succ = V := by
          ext i j; simp [A]
        rw [Fin.succAbove_zero, hsub]
        simp [A]
      -- `E` puts `[[z 0, -b], [g, a]]` in top-left 2×2 block and `1` on remaining diagonal
      let j1 : Fin (k + 2) := (0 : Fin (k + 1)).succ
      let E : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
        Matrix.of (Fin.cons
          (Fin.cons (z 0) (Pi.single (0 : Fin (k + 1)) (-b)))
          (fun i => Fin.cons (if i = 0 then (g : ℤ) else 0)
            (if i = 0 then Pi.single (0 : Fin (k + 1)) a else Pi.single i (1 : ℤ))))
      have hE_det : E.det = 1 := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hrest : (∑ j : Fin k,
            (-1 : ℤ) ^ (j.succ.succ : ℕ) * E 0 j.succ.succ *
              (E.submatrix Fin.succ j.succ.succ.succAbove).det) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          simp [E, Pi.single_apply]
        rw [hrest, add_zero]
        -- Submatrix for `j = 0`: `diag(a, 1, ..., 1)`
        have hsub0 : E.submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
            Matrix.diagonal (Fin.cons a (fun _ : Fin k => (1 : ℤ))) := by
          ext i c
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ c <;>
            simp [E, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
        -- Submatrix for `j = j1`: `diag(g, 1, ..., 1)`
        have hj1_0 : j1.succAbove (0 : Fin (k + 1)) = 0 := by
          have hlt : ((0 : Fin (k + 1)).castSucc : Fin (k + 2)) < j1 := by
            simp [j1, Fin.lt_def]
          simpa using Fin.succAbove_of_castSucc_lt j1 (0 : Fin (k + 1)) hlt
        have hj1_succ : ∀ r : Fin k, j1.succAbove r.succ = r.succ.succ := fun r => by
          have hle : j1 ≤ (r.succ.castSucc : Fin (k + 2)) := by
            simp [j1, Fin.le_def]
          exact Fin.succAbove_of_le_castSucc j1 r.succ hle
        have hsub1 : E.submatrix Fin.succ j1.succAbove =
            Matrix.diagonal (Fin.cons (g : ℤ) (fun _ : Fin k => (1 : ℤ))) := by
          ext i c
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ c
          · simp [E, hj1_0]
          · intro r; simp [E, hj1_succ, Matrix.diagonal_apply]; exact fun h => absurd h.symm (Fin.succ_ne_zero r)
          · intro s; simp [E, hj1_0]
          · intro s r; simp [E, hj1_succ, Matrix.diagonal_apply, Pi.single_apply, Fin.succ_inj, eq_comm]
        have hdet0 : (E.submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det = a := by
          rw [hsub0, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
        have hdet1 : (E.submatrix Fin.succ j1.succAbove).det = (g : ℤ) := by
          rw [hsub1, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
        have hE00 : E 0 0 = z 0 := by simp [E]
        have hE01 : E 0 j1 = -b := by simp [E, j1, Pi.single_apply]
        change (-1 : ℤ) ^ (0 : ℕ) * E 0 0 * (E.submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det +
            (-1 : ℤ) ^ (j1 : ℕ) * E 0 j1 * (E.submatrix Fin.succ j1.succAbove).det = 1
        rw [hE00, hE01, hdet0, hdet1]
        have hj1_val : (j1 : ℕ) = 1 := rfl
        rw [hj1_val]
        linarith
      refine ⟨A * E, ?_, ?_⟩
      · rw [Matrix.det_mul, hA_det, hE_det, mul_one, hV_det]
      · ext i
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hzero : (∑ r : Fin k, A i r.succ.succ * E r.succ.succ 0) = 0 := by
          refine Finset.sum_eq_zero (fun r _ => ?_)
          simp [E]
        rw [hzero, add_zero]
        refine Fin.cases ?_ ?_ i
        · simp [A, E]
        · intro s
          have hVs : V s 0 = y s := congrFun hV_col s
          simp [A, E, hVs, mul_comm, hgy s, zTail]

/-! ### Section 3.3: Householder reflection -/

/-- Given any nonzero `v : Fin (k + 1) → ℝ`, constructs an orthogonal reflection `H`
(`H.transpose = H`, `H * H = 1`, `|H.det| = 1`) sending `v` to `s • e_0` with `|s| = euclidNorm v`. -/
lemma exists_householder {k : ℕ} (v : Fin (k + 1) → ℝ) (hv : v ≠ 0) :
    ∃ (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (s : ℝ),
      |H.det| = 1 ∧
      |s| = euclidNorm v ∧
      (∀ x : Fin (k + 1) → ℝ, euclidNorm (H.mulVec x) = euclidNorm x) ∧
      H.mulVec v = s • Pi.single (0 : Fin (k + 1)) (1 : ℝ) := by
  let r : ℝ := euclidNorm v
  have hr_pos : 0 < r := euclidNorm_pos hv
  have hr_sq : r ^ 2 = ∑ i : Fin (k + 1), (v i) ^ 2 := euclidNorm_sq v
  let s : ℝ := if 0 ≤ v 0 then -r else r
  have hs_abs : |s| = r := by
    by_cases h0 : 0 ≤ v 0 <;> simp [s, h0, abs_of_pos hr_pos]
  have hs_sq : s ^ 2 = r ^ 2 := by
    rw [← sq_abs s, hs_abs]
  have hsv0 : s * v 0 ≤ 0 := by
    by_cases h0 : 0 ≤ v 0
    · simp only [s, h0, ↓reduceIte]; nlinarith
    · simp only [s, h0, ↓reduceIte]; push_neg at h0; nlinarith
  let e0 : Fin (k + 1) → ℝ := Pi.single 0 1
  let u : Fin (k + 1) → ℝ := fun i => v i - s * e0 i
  have hu_dot : dotProduct u u = 2 * (r ^ 2 - s * v 0) := by
    have h1 : dotProduct u u =
        (∑ i : Fin (k + 1), (v i) ^ 2) - 2 * s * (∑ i : Fin (k + 1), v i * e0 i) +
        s ^ 2 * (∑ i : Fin (k + 1), (e0 i) ^ 2) := by
      simp only [dotProduct, u, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hve : (∑ i : Fin (k + 1), v i * e0 i) = v 0 := by
      simp [e0, Pi.single_apply]
    have hee : (∑ i : Fin (k + 1), (e0 i) ^ 2) = 1 := by
      simp [e0, Pi.single_apply]
    rw [h1, ← hr_sq, hve, hee, hs_sq]
    ring
  have hu_pos : 0 < dotProduct u u := by
    rw [hu_dot]
    nlinarith
  have huv_dot : 2 * dotProduct u v = dotProduct u u := by
    have h1 : dotProduct u v = (∑ i : Fin (k + 1), (v i) ^ 2) - s * (∑ i : Fin (k + 1), e0 i * v i) := by
      simp only [dotProduct, u, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hev : (∑ i : Fin (k + 1), e0 i * v i) = v 0 := by
      simp [e0, Pi.single_apply]
    rw [h1, ← hr_sq, hev, hu_dot]
  let c : ℝ := 2 / dotProduct u u
  let H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    1 - c • Matrix.vecMulVec u u
  have hH_symm : ∀ i j, H i j = H j i := by
    intro i j
    simp [H, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
  have hH_sq : H * H = 1 := by
    ext i j
    have hmul : (H * H) i j =
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i j -
        2 * c * (u i * u j) + c ^ 2 * (dotProduct u u) * (u i * u j) := by
      simp only [Matrix.mul_apply, H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Matrix.one_apply]
      have hexp : ∀ l : Fin (k + 1),
          ((if i = l then (1 : ℝ) else 0) - c * (u i * u l)) *
            ((if l = j then (1 : ℝ) else 0) - c * (u l * u j)) =
          (if i = l then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) -
          c * ((if i = l then (1 : ℝ) else 0) * (u l * u j)) -
          c * ((u i * u l) * (if l = j then (1 : ℝ) else 0)) +
          c ^ 2 * (u i * u j) * (u l * u l) := fun l => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : (∑ l : Fin (k + 1), (if i = l then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)) =
          if i = j then 1 else 0 := by
        simp [eq_comm]
      have h2 : (∑ l : Fin (k + 1), (if i = l then (1 : ℝ) else 0) * (u l * u j)) = u i * u j := by
        simp [eq_comm]
      have h3 : (∑ l : Fin (k + 1), (u i * u l) * (if l = j then (1 : ℝ) else 0)) = u i * u j := by
        simp
      rw [h1, h2, h3]
      change (if i = j then (1 : ℝ) else 0) - c * (u i * u j) - c * (u i * u j) +
          c ^ 2 * (u i * u j) * dotProduct u u = _
      ring
    rw [hmul]
    have hc_cancel : c ^ 2 * dotProduct u u = 2 * c := by
      simp only [c]
      field_simp [hu_pos.ne']
    rw [hc_cancel]
    ring
  have hH_det : |H.det| = 1 := by
    have hdet2 : H.det ^ 2 = 1 := by
      rw [sq, ← Matrix.det_mul, hH_sq, Matrix.det_one]
    rcases sq_eq_one_iff.mp hdet2 with h | h <;> simp [h]
  have hH_norm : ∀ x : Fin (k + 1) → ℝ, euclidNorm (H.mulVec x) = euclidNorm x := by
    intro x
    unfold euclidNorm
    congr 1
    calc
      ∑ i : Fin (k + 1), (H.mulVec x i) ^ 2
          = ∑ i : Fin (k + 1), (H.mulVec x i) * (∑ j : Fin (k + 1), H i j * x j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_); rw [sq]; rfl
      _ = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (H.mulVec x i) * (H i j * x j) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
      _ = ∑ j : Fin (k + 1), ∑ i : Fin (k + 1), (H j i * H.mulVec x i) * x j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
              rw [hH_symm i j]; ring
      _ = ∑ j : Fin (k + 1), (H.mulVec (H.mulVec x) j) * x j := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [← Finset.sum_mul]; rfl
      _ = ∑ j : Fin (k + 1), (x j) ^ 2 := by
              rw [Matrix.mulVec_mulVec, hH_sq, Matrix.one_mulVec]
              refine Finset.sum_congr rfl (fun j _ => (sq (x j)).symm)
  have hH_v : H.mulVec v = s • e0 := by
    ext i
    have hmul : H.mulVec v i = v i - c * dotProduct u v * u i := by
      simp only [Matrix.mulVec, dotProduct, H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin (k + 1), (if i = j then (1 : ℝ) else 0) * v j) = v i := by simp
      have h2 : (∑ j : Fin (k + 1), c * (u i * u j) * v j) =
          c * (∑ j : Fin (k + 1), u j * v j) * u i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, h2]
    rw [hmul]
    have hc_uv : c * dotProduct u v = 1 := by
      simp only [c]
      rw [div_mul_eq_mul_div, huv_dot, div_self hu_pos.ne']
    rw [hc_uv, one_mul]
    simp [u]
  exact ⟨H, s, hH_det, hs_abs, hH_norm, hH_v⟩

/-! ### Section 3.4: Shortest nonzero lattice vector -/

/-- Every full-rank lattice `B(ℤ^{k+1})` attains a shortest nonzero vector `B z1`,
and `z1` is automatically primitive. -/
lemma exists_shortest_lattice_vector {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hB : B.det ≠ 0) :
    ∃ z1 : Fin (k + 1) → ℤ,
      z1 ≠ 0 ∧
      (∀ z : Fin (k + 1) → ℤ, z ≠ 0 →
        euclidNorm (B.mulVec (fun r => (z1 r : ℝ))) ≤
          euclidNorm (B.mulVec (fun r => (z r : ℝ)))) ∧
      (∀ d : ℕ, (∀ i : Fin (k + 1), (d : ℤ) ∣ z1 i) → d = 1) := by
  let e0 : Fin (k + 1) → ℤ := Pi.single 0 1
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [e0] at this
  let R : ℝ := euclidNorm (B.mulVec (fun r => (e0 r : ℝ)))
  let C : ℝ := ∑ r : Fin (k + 1), ∑ j : Fin (k + 1), |B⁻¹ r j|
  let M : ℤ := max 1 (Nat.ceil (C * R) : ℤ)
  have hM_ge_one : (1 : ℤ) ≤ M := le_max_left _ _
  have hCR_le_M : C * R ≤ (M : ℝ) := by
    have h1 : (Nat.ceil (C * R) : ℤ) ≤ M := le_max_right (1 : ℤ) (Nat.ceil (C * R) : ℤ)
    have h2 : ((Nat.ceil (C * R) : ℤ) : ℝ) ≤ (M : ℝ) := Int.cast_le.mpr h1
    exact le_trans (Nat.le_ceil _) (by simpa using h2)
  let box : Finset (Fin (k + 1) → ℤ) :=
    (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc (-M) M)).erase 0
  have he0_mem : e0 ∈ box := by
    rw [Finset.mem_erase, Fintype.mem_piFinset]
    refine ⟨he0_ne, fun i => ?_⟩
    rw [Finset.mem_Icc]
    by_cases hi : i = 0
    · subst hi; simp [e0]; omega
    · simp [e0, hi]; omega
  obtain ⟨z1, hz1_mem, hz1_box_min⟩ :=
    Finset.exists_min_image box (fun z => euclidNorm (B.mulVec (fun r => (z r : ℝ)))) ⟨e0, he0_mem⟩
  have hz1_ne : z1 ≠ 0 := (Finset.mem_erase.mp hz1_mem).1
  have hz1_min : ∀ z : Fin (k + 1) → ℤ, z ≠ 0 →
      euclidNorm (B.mulVec (fun r => (z1 r : ℝ))) ≤
        euclidNorm (B.mulVec (fun r => (z r : ℝ))) := by
    intro z hz
    by_cases hleR : euclidNorm (B.mulVec (fun r => (z r : ℝ))) ≤ R
    · have hz_mem : z ∈ box := by
        rw [Finset.mem_erase, Fintype.mem_piFinset]
        refine ⟨hz, fun i => ?_⟩
        rw [Finset.mem_Icc]
        have hC_nonneg : 0 ≤ C :=
          Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
        have habs : |(z i : ℝ)| ≤ (M : ℝ) := by
          calc
            |(z i : ℝ)| ≤ C * euclidNorm (B.mulVec (fun r => (z r : ℝ))) :=
              abs_coord_le_of_mulVec B hB (fun r => (z r : ℝ)) i
            _ ≤ C * R := mul_le_mul_of_nonneg_left hleR hC_nonneg
            _ ≤ (M : ℝ) := hCR_le_M
        have habs' : |z i| ≤ M := by exact_mod_cast habs
        exact abs_le.mp habs'
      exact hz1_box_min z hz_mem
    · push_neg at hleR
      exact le_trans (hz1_box_min e0 he0_mem) hleR.le
  have hz1_prim : ∀ d : ℕ, (∀ i : Fin (k + 1), (d : ℤ) ∣ z1 i) → d = 1 := by
    intro d hd
    by_cases hd0 : d = 0
    · exfalso
      apply hz1_ne
      ext i
      have h0 := hd i
      rw [hd0, Nat.cast_zero, zero_dvd_iff] at h0
      exact h0
    · by_contra hd1
      have hd2 : 2 ≤ d := by omega
      let z' : Fin (k + 1) → ℤ := fun i => z1 i / (d : ℤ)
      have hz1_eq : ∀ i, z1 i = (d : ℤ) * z' i := fun i => (Int.mul_ediv_cancel' (hd i)).symm
      have hz'_ne : z' ≠ 0 := by
        intro h0
        apply hz1_ne
        ext i; rw [hz1_eq i, h0]; simp
      have hz'_real_ne : (fun r => (z' r : ℝ)) ≠ 0 := by
        intro h0
        apply hz'_ne
        ext i
        have := congrFun h0 i
        exact Int.cast_eq_zero.mp this
      have hscale : B.mulVec (fun r => (z1 r : ℝ)) =
          (d : ℝ) • B.mulVec (fun r => (z' r : ℝ)) := by
        rw [← Matrix.mulVec_smul]
        congr 1
        ext r
        rw [hz1_eq r]
        simp
      have hmin := hz1_min z' hz'_ne
      rw [hscale, euclidNorm_smul, abs_of_nonneg (Nat.cast_nonneg d)] at hmin
      have hpos : 0 < euclidNorm (B.mulVec (fun r => (z' r : ℝ))) :=
        euclidNorm_pos (mulVec_ne_zero_of_det_ne_zero hB hz'_real_ne)
      have hd_le : (d : ℝ) ≤ 1 := by nlinarith
      have hd_nat : d ≤ 1 := by exact_mod_cast hd_le
      omega
  exact ⟨z1, hz1_ne, hz1_min, hz1_prim⟩

/-! ### Section 3.5: Hermite–KZ Reduction Theorem -/

/-- Induction core on `k : ℕ` (dimension `k + 1`). -/
theorem hermite_kz_reduction_succ :
    ∀ (k : ℕ) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ), B.det ≠ 0 →
      ∃ Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
        Z.det ≠ 0 ∧
        ∏ j : Fin (k + 1), euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j) ≤
          (2 / Real.sqrt 3) ^ ((k + 1) * k / 2) * |B.det|
  | 0, B, _ => by
    refine ⟨1, by simp, ?_⟩
    have hmap : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hmap, Matrix.mul_one, Fin.prod_univ_one]
    simp [euclidNorm, Matrix.det_fin_one, Real.sqrt_sq_eq_abs]
  | k + 1, B, hB => by
    -- 1. Shortest nonzero lattice vector `z1`
    obtain ⟨z1, hz1_ne, hz1_min, hz1_prim⟩ := exists_shortest_lattice_vector B hB
    -- 2. Extend `z1` to unimodular `U ∈ GL_{k+2}(ℤ)`
    obtain ⟨U, hU_det, hU_col⟩ := exists_unimodular_first_col (k + 1) z1 hz1_prim
    have hU_det_ne : U.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hU_det; norm_num at hU_det
    let Btilde : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := B * U.map (Int.cast : ℤ → ℝ)
    have hU_real_det : |(U.map (Int.cast : ℤ → ℝ)).det| = 1 := by
      have hcast : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
        ((Int.castRingHom ℝ).map_det U).symm
      rw [hcast]
      exact_mod_cast hU_det
    have hBtilde_det : |Btilde.det| = |B.det| := by
      rw [Matrix.det_mul, abs_mul, hU_real_det, mul_one]
    -- First column of `Btilde` is `v1 = B z1 ≠ 0`
    let v1 : Fin (k + 2) → ℝ := B.mulVec (fun r => (z1 r : ℝ))
    have hz1_real_ne : (fun r => (z1 r : ℝ)) ≠ 0 := by
      intro h0; apply hz1_ne; ext r; exact Int.cast_eq_zero.mp (congrFun h0 r)
    have hv1_ne : v1 ≠ 0 := mulVec_ne_zero_of_det_ne_zero hB hz1_real_ne
    have hBtilde_col0 : (fun i => Btilde i 0) = v1 := by
      ext i
      simp only [Btilde, v1, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [congrFun hU_col r]
    -- 3. Householder reflection `H` rotating `v1` onto `s • e_0`
    obtain ⟨H, s, hH_det, hs_abs, hH_norm, hH_v1⟩ := exists_householder v1 hv1_ne
    have hs_ne : s ≠ 0 := by
      intro hs0; rw [hs0, abs_zero] at hs_abs; exact (euclidNorm_pos hv1_ne).ne' hs_abs.symm
    let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := H * Btilde
    have hM_col0 : ∀ i : Fin (k + 2), M i 0 = if i = 0 then s else 0 := by
      intro i
      have h1 : M i 0 = H.mulVec v1 i := by
        simp only [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← congrFun hBtilde_col0 r]
      rw [h1, hH_v1]
      simp [Pi.single_apply]
    let rVec : Fin (k + 1) → ℝ := fun j => M 0 j.succ
    let B1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := M.submatrix Fin.succ Fin.succ
    have hM_det : M.det = s * B1.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : (∑ i : Fin (k + 1),
          (-1 : ℝ) ^ (i.succ : ℕ) * M i.succ 0 * (M.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        simp [hM_col0 i.succ]
      rw [htail, add_zero]
      have hsub : M.submatrix Fin.succ Fin.succ = B1 := rfl
      rw [Fin.succAbove_zero, hsub, hM_col0 0]
      simp
    have hdet_rel : |B.det| = euclidNorm v1 * |B1.det| := by
      calc
        |B.det| = |Btilde.det| := hBtilde_det.symm
        _ = |H.det| * |Btilde.det| := by rw [hH_det, one_mul]
        _ = |M.det| := by rw [← abs_mul, ← Matrix.det_mul]
        _ = |s| * |B1.det| := by rw [hM_det, abs_mul]
        _ = euclidNorm v1 * |B1.det| := by rw [hs_abs]
    have hB1_det : B1.det ≠ 0 := by
      intro h0
      rw [h0, abs_zero, mul_zero] at hdet_rel
      exact hB (abs_eq_zero.mp hdet_rel)
    -- 4. Apply IH to `B1`
    obtain ⟨Zbar, hZbar_det, hZbar_bound⟩ := hermite_kz_reduction_succ k B1 hB1_det
    -- 5. Size-reduce the top row via `t j = -round(alpha j / s)`
    let alpha : Fin (k + 1) → ℝ := fun j => ∑ i : Fin (k + 1), rVec i * (Zbar i j : ℝ)
    let t : Fin (k + 1) → ℤ := fun j => -round (alpha j / s)
    have ht_bound : ∀ j : Fin (k + 1), |s * (t j : ℝ) + alpha j| ≤ (1 / 2) * euclidNorm v1 := by
      intro j
      have hround := abs_sub_round (alpha j / s)
      have hmul : |s| * |alpha j / s - (round (alpha j / s) : ℝ)| ≤ |s| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hround (abs_nonneg s)
      rw [← abs_mul] at hmul
      have hrew : s * (alpha j / s - (round (alpha j / s) : ℝ)) = s * (t j : ℝ) + alpha j := by
        simp only [t, Int.cast_neg]
        field_simp [hs_ne]
        ring
      rw [hrew, hs_abs] at hmul
      linarith
    -- 6. Assemble `W = [[1, t^T], [0, Zbar]]` and `Z = U * W`
    let W : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
      Matrix.of (Fin.cons (Fin.cons 1 t)
        (fun i => Fin.cons 0 (fun j => Zbar i j)))
    have hW_det : W.det = Zbar.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : (∑ i : Fin (k + 1),
          (-1 : ℤ) ^ (i.succ : ℕ) * W i.succ 0 * (W.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        simp [W]
      rw [htail, add_zero]
      have hsub : W.submatrix Fin.succ Fin.succ = Zbar := by
        ext i j; simp [W]
      rw [Fin.succAbove_zero, hsub]
      simp [W]
    let Z : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := U * W
    have hZ_det : Z.det ≠ 0 := by
      rw [Matrix.det_mul, hW_det]
      exact mul_ne_zero hU_det_ne hZbar_det
    have hZ_map : Z.map (Int.cast : ℤ → ℝ) =
        U.map (Int.cast : ℤ → ℝ) * W.map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [Z, Matrix.mul_apply]
    have hBZ : B * Z.map (Int.cast : ℤ → ℝ) = Btilde * W.map (Int.cast : ℤ → ℝ) := by
      rw [hZ_map, Matrix.mul_assoc]
    -- Column 0 of `B * Z` is `v1`
    have hcol0 : (B * Z.map (Int.cast : ℤ → ℝ)).transpose 0 = v1 := by
      rw [hBZ]
      ext i
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply]
      rw [Fin.sum_univ_succ]
      have hzero : (∑ r : Fin (k + 1), Btilde i r.succ * (W r.succ 0 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero (fun r _ => ?_); simp [W]
      rw [hzero, add_zero]
      have hW00 : (W 0 0 : ℝ) = 1 := by simp [W]
      rw [hW00, mul_one, congrFun hBtilde_col0 i]
    -- Column `j.succ` of `B * Z` satisfies the `(2 / √3)` bound
    have hcol_succ : ∀ j : Fin (k + 1),
        euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ) ≤
          (2 / Real.sqrt 3) * euclidNorm ((B1 * Zbar.map (Int.cast : ℤ → ℝ)).transpose j) := by
      intro j
      let wj : Fin (k + 2) → ℤ := fun r => W r j.succ
      have hwj_ne : wj ≠ 0 := by
        intro h0
        have hcolZ : ∀ i : Fin (k + 1), Zbar i j = 0 := fun i => by
          have := congrFun h0 i.succ
          simpa [wj, W] using this
        have hzero_vec : Zbar.mulVec (Pi.single j (1 : ℤ)) = 0 := by
          ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, hcolZ i]
        have he_ne : (Pi.single j (1 : ℤ) : Fin (k + 1) → ℤ) ≠ 0 := by
          intro h; have := congrFun h j; simp at this
        exact mulVec_ne_zero_of_det_ne_zero hZbar_det he_ne hzero_vec
      let zFull : Fin (k + 2) → ℤ := U.mulVec wj
      have hzFull_ne : zFull ≠ 0 := mulVec_ne_zero_of_det_ne_zero hU_det_ne hwj_ne
      have hcol_eq : (B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ =
          B.mulVec (fun r => (zFull r : ℝ)) := by
        ext i
        simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec,
          dotProduct, zFull, Z, wj, Int.cast_sum, Int.cast_mul]
      have hcol_Btilde : (B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ =
          Btilde.mulVec (fun r => (wj r : ℝ)) := by
        rw [hBZ]
        ext i
        simp [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, wj]
      have hmin_j : euclidNorm v1 ≤ euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ) := by
        rw [hcol_eq]
        exact hz1_min zFull hzFull_ne
      -- Express `H.mulVec (column j.succ) = M.mulVec wj` as `Fin.cons (s * t j + alpha j) b_j`
      let bj : Fin (k + 1) → ℝ := (B1 * Zbar.map (Int.cast : ℤ → ℝ)).transpose j
      have hMwj : M.mulVec (fun r => (wj r : ℝ)) = Fin.cons (s * (t j : ℝ) + alpha j) bj := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, alpha, rVec, wj, W]
          simp [hM_col0 0]
        · intro l
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_succ, bj,
            Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, B1, Matrix.submatrix_apply,
            wj, W]
          simp [hM_col0 l.succ]
      have hnorm_eq : euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ) =
          euclidNorm (Fin.cons (s * (t j : ℝ) + alpha j) bj) := by
        rw [hcol_Btilde, ← hH_norm (Btilde.mulVec (fun r => (wj r : ℝ))), Matrix.mulVec_mulVec]
        change euclidNorm (M.mulVec (fun r => (wj r : ℝ))) = _
        rw [hMwj]
      -- Quadratic inequality: `c^2 ≤ (1/4) a^2 + b^2` and `a ≤ c` implies `c ≤ (2/√3) b`
      set aN : ℝ := euclidNorm v1
      set bN : ℝ := euclidNorm bj
      set cN : ℝ := euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ)
      have hc_sq : cN ^ 2 = (s * (t j : ℝ) + alpha j) ^ 2 + bN ^ 2 := by
        rw [hnorm_eq, euclidNorm_cons_sq]
      have htop_sq : (s * (t j : ℝ) + alpha j) ^ 2 ≤ (1 / 4) * aN ^ 2 := by
        have h1 := ht_bound j
        have h2 : |s * (t j : ℝ) + alpha j| ^ 2 ≤ ((1 / 2) * aN) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        linarith
      have ha_sq_le_c_sq : aN ^ 2 ≤ cN ^ 2 :=
        pow_le_pow_left₀ (euclidNorm_nonneg _) hmin_j 2
      have h34 : (3 / 4) * aN ^ 2 ≤ bN ^ 2 := by linarith
      have hc_sq_le : cN ^ 2 ≤ (4 / 3) * bN ^ 2 := by linarith
      have htarget_sq : ((2 / Real.sqrt 3) * bN) ^ 2 = (4 / 3) * bN ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      have htarget_nonneg : 0 ≤ (2 / Real.sqrt 3) * bN :=
        mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg 3)) (euclidNorm_nonneg _)
      have hcN_nonneg : 0 ≤ cN := euclidNorm_nonneg _
      rw [← Real.sqrt_sq hcN_nonneg, ← Real.sqrt_sq htarget_nonneg, htarget_sq]
      exact Real.sqrt_le_sqrt hc_sq_le
    -- 7. Multiply over all `j : Fin (k + 2)`
    refine ⟨Z, hZ_det, ?_⟩
    rw [Fin.prod_univ_succ, hcol0]
    have hcoeff_nonneg : 0 ≤ (2 / Real.sqrt 3 : ℝ) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg 3)
    have hprod_le :
        (∏ j : Fin (k + 1), euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ)) ≤
          (2 / Real.sqrt 3) ^ (k + 1) *
            ∏ j : Fin (k + 1), euclidNorm ((B1 * Zbar.map (Int.cast : ℤ → ℝ)).transpose j) := by
      calc
        (∏ j : Fin (k + 1), euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ))
            ≤ ∏ j : Fin (k + 1),
                ((2 / Real.sqrt 3) * euclidNorm ((B1 * Zbar.map (Int.cast : ℤ → ℝ)).transpose j)) :=
              Finset.prod_le_prod (fun j _ => euclidNorm_nonneg _) (fun j _ => hcol_succ j)
        _ = (2 / Real.sqrt 3) ^ (k + 1) *
              ∏ j : Fin (k + 1), euclidNorm ((B1 * Zbar.map (Int.cast : ℤ → ℝ)).transpose j) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hexp : (k + 2) * (k + 1) / 2 = (k + 1) + (k + 1) * k / 2 := by
      have hnum : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [hnum, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), add_comm]
    calc
      euclidNorm v1 * ∏ j : Fin (k + 1), euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j.succ)
          ≤ euclidNorm v1 * ((2 / Real.sqrt 3) ^ (k + 1) *
              ∏ j : Fin (k + 1), euclidNorm ((B1 * Zbar.map (Int.cast : ℤ → ℝ)).transpose j)) :=
            mul_le_mul_of_nonneg_left hprod_le (euclidNorm_nonneg _)
      _ ≤ euclidNorm v1 * ((2 / Real.sqrt 3) ^ (k + 1) *
            ((2 / Real.sqrt 3) ^ ((k + 1) * k / 2) * |B1.det|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hZbar_bound (pow_nonneg hcoeff_nonneg _))
              (euclidNorm_nonneg _)
      _ = (2 / Real.sqrt 3) ^ ((k + 1) + (k + 1) * k / 2) * (euclidNorm v1 * |B1.det|) := by
            rw [pow_add]; ring
      _ = (2 / Real.sqrt 3) ^ ((k + 2) * (k + 1) / 2) * |B.det| := by
            rw [← hexp, ← hdet_rel]

/-- Public wrapper for any dimension `m ≥ 1`. -/
theorem hermite_kz_reduction {m : ℕ} (hm : 1 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0) :
    ∃ Z : Matrix (Fin m) (Fin m) ℤ,
      Z.det ≠ 0 ∧
      ∏ j : Fin m, euclidNorm ((B * Z.map (Int.cast : ℤ → ℝ)).transpose j) ≤
        (2 / Real.sqrt 3) ^ (m * (m - 1) / 2) * |B.det| := by
  cases m with
  | zero => omega
  | succ k =>
    simpa using hermite_kz_reduction_succ k B hB

/-! ===== M4_GreedyMinima.lean ===== -/

/-! ### Section 4.1: `ℓ∞` norm, archimedean gauge, and linear-independence helpers -/

/-- Explicit `ℓ∞` norm on `Fin n → ℝ` (avoids `WithLp` coercions with `Matrix.mulVec`). -/
noncomputable def supNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i : Fin n => |x i|)
  else 0

lemma supNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ supNorm x := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · simp only [supNorm, h, ↓reduceDIte]
    obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg (x i)) (Finset.le_sup' (fun j : Fin n => |x j|) hi)
  · simp [supNorm, h]

lemma abs_le_supNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ supNorm x := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [supNorm, h, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)

lemma supNorm_le_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (r : ℝ) :
    supNorm x ≤ r ↔ ∀ i : Fin n, |x i| ≤ r := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp only [supNorm, h, ↓reduceDIte]
  constructor
  · intro hle i
    exact le_trans (Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)) hle
  · intro hall
    exact Finset.sup'_le h _ (fun i _ => hall i)

lemma supNorm_lt_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (r : ℝ) :
    supNorm x < r ↔ ∀ i : Fin n, |x i| < r := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  constructor
  · intro hlt i
    exact lt_of_le_of_lt (abs_le_supNorm x i) hlt
  · intro hall
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => |x i|) h
    have hle : supNorm x ≤ |x i0| := (supNorm_le_iff hn x |x i0|).mpr (fun i => hi0 i (Finset.mem_univ i))
    exact lt_of_le_of_lt hle (hall i0)

lemma supNorm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < supNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_supNorm x i)

lemma supNorm_le_euclidNorm {n : ℕ} (x : Fin n → ℝ) :
    supNorm x ≤ euclidNorm x := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · simp only [supNorm, h, ↓reduceDIte]
    exact Finset.sup'_le h _ (fun i _ => abs_le_euclidNorm x i)
  · simp only [supNorm, h, ↓reduceDIte]
    exact euclidNorm_nonneg x

/-- Coordinate bound in terms of `supNorm` for an invertible real matrix. -/
lemma abs_coord_le_of_mulVec_supNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (z : Fin n → ℝ) (i : Fin n) :
    |z i| ≤ (∑ r : Fin n, ∑ j : Fin n, |M⁻¹ r j|) * supNorm (M.mulVec z) := by
  have hinv : M⁻¹.mulVec (M.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]
  have hi : |z i| ≤ (∑ j : Fin n, |M⁻¹ i j|) * supNorm (M.mulVec z) := by
    conv_lhs => rw [← hinv]
    calc
      |(M⁻¹.mulVec (M.mulVec z)) i|
          = |∑ j : Fin n, M⁻¹ i j * (M.mulVec z) j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, |M⁻¹ i j * (M.mulVec z) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |M⁻¹ i j| * |(M.mulVec z) j| := by
            refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j : Fin n, |M⁻¹ i j| * supNorm (M.mulVec z) := by
            refine Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (abs_le_supNorm (M.mulVec z) j) (abs_nonneg _))
      _ = (∑ j : Fin n, |M⁻¹ i j|) * supNorm (M.mulVec z) := (Finset.sum_mul _ _ _).symm
  have hsum_le : (∑ j : Fin n, |M⁻¹ i j|) ≤ ∑ r : Fin n, ∑ j : Fin n, |M⁻¹ r j| :=
    Finset.single_le_sum (f := fun r => ∑ j : Fin n, |M⁻¹ r j|)
      (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i)
  exact le_trans hi (mul_le_mul_of_nonneg_right hsum_le (supNorm_nonneg _))

/-- Normalized archimedean gauge `g(y) = ‖T y‖_∞`. -/
noncomputable def archGauge {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℚ) : ℝ :=
  supNorm (T.mulVec (fun r => (y r : ℝ)))

/-- Compatibility between `T.mulVec (B.mulVec z)` and `(T * B).mulVec z`. -/
lemma mulVec_Bnorm_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (T : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℤ) :
    T.mulVec (fun r => (B.mulVec (fun s => (z s : ℚ)) r : ℝ)) =
      (T * B.map (Rat.cast : ℚ → ℝ)).mulVec (fun s => (z s : ℝ)) := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext r
  simp [Matrix.mulVec, dotProduct]

/-- For a linearly independent family `v : Fin n → V` and `j ∉ s`, `v j ∉ span (v '' s)`. -/
lemma not_mem_span_image_of_linearIndependent {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℚ V] {v : Fin n → V} (hv : LinearIndependent ℚ v)
    (s : Set (Fin n)) (j : Fin n) (hj : j ∉ s) :
    v j ∉ Submodule.span ℚ (v '' s) := by
  classical
  intro hx
  let vS : {r : Fin n // r ∈ s} → V := fun r => v r.1
  have hrange : Set.range vS = v '' s := by
    ext y
    simp [vS]
  have hx' : v j ∈ Submodule.span ℚ (Set.range vS) := hrange.symm ▸ hx
  have hvS : LinearIndependent ℚ vS := hv.comp Subtype.val Subtype.val_injective
  let bS : Module.Basis {r : Fin n // r ∈ s} ℚ (Submodule.span ℚ (Set.range vS)) :=
    Module.Basis.span hvS
  have hrep : (∑ i : {r : Fin n // r ∈ s}, bS.repr ⟨v j, hx'⟩ i • v i.1) = v j := by
    have h1 := congrArg Subtype.val (bS.sum_repr ⟨v j, hx'⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    simpa only [bS, Submodule.coe_smul_of_tower, Module.Basis.span_apply, vS] using h1
  let g : Fin n → ℚ := fun r =>
    (if hr : r ∈ s then bS.repr ⟨v j, hx'⟩ ⟨r, hr⟩ else 0) - (if r = j then 1 else 0)
  have hsum_s :
      (∑ r : Fin n, (if hr : r ∈ s then bS.repr ⟨v j, hx'⟩ ⟨r, hr⟩ else 0) • v r) =
        ∑ i : {r : Fin n // r ∈ s}, bS.repr ⟨v j, hx'⟩ i • v i.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun r : Fin n => r ∈ s)]
    have hright : (∑ i : {r : Fin n // r ∉ s},
        (if hr : i.1 ∈ s then bS.repr ⟨v j, hx'⟩ ⟨i.1, hr⟩ else 0) • v i.1) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp [i.2]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [i.2]
  have hsum_zero : (∑ r : Fin n, g r • v r) = 0 := by
    simp only [g, sub_smul, Finset.sum_sub_distrib, hsum_s, hrep]
    have hj_sum : (∑ r : Fin n, (if r = j then (1 : ℚ) else 0) • v r) = v j := by
      simp
    rw [hj_sum, sub_self]
  have hgj : g j = 0 := Fintype.linearIndependent_iff.mp hv g hsum_zero j
  simp [g, hj] at hgj

/-! ### Section 4.2: Recursive construction of the greedy successive-minima basis -/

/-- One greedy extension step: given `m < n` linearly independent vectors `v_prev`,
finds a lattice vector `B z_min` outside `span (range v_prev)` minimizing `archGauge T`. -/
lemma extend_greedy_step {n m : ℕ} (hm : m < n)
    (B : Matrix (Fin n) (Fin n) ℚ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hBnorm_det : (T * B.map (Rat.cast : ℚ → ℝ)).det ≠ 0)
    (v_prev : Fin m → Fin n → ℚ) (hv_ind : LinearIndependent ℚ v_prev) :
    ∃ (z_min : Fin n → ℤ),
      B.mulVec (fun r => (z_min r : ℚ)) ∉ Submodule.span ℚ (Set.range v_prev) ∧
      ∀ z : Fin n → ℤ,
        B.mulVec (fun r => (z r : ℚ)) ∉ Submodule.span ℚ (Set.range v_prev) →
        archGauge T (B.mulVec (fun r => (z_min r : ℚ))) ≤
          archGauge T (B.mulVec (fun r => (z r : ℚ))) := by
  classical
  let Bnorm : Matrix (Fin n) (Fin n) ℝ := T * B.map (Rat.cast : ℚ → ℝ)
  have hB_det : B.det ≠ 0 := by
    intro h0
    apply hBnorm_det
    have hmap : (B.map (Rat.cast : ℚ → ℝ)).det = (B.det : ℝ) :=
      ((Rat.castHom ℝ).map_det B).symm
    rw [Matrix.det_mul, hmap, h0, Rat.cast_zero, mul_zero]
  let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range v_prev)
  -- Step 1: Some basis column of `B` lies outside `V` (since `dim V = m < n`).
  have hex_col : ∃ j0 : Fin n, B.mulVec (fun r => ((Pi.single j0 (1 : ℤ) : Fin n → ℤ) r : ℚ)) ∉ V := by
    by_contra hall
    push_neg at hall
    have hV_top : V = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : w = ∑ j : Fin n, (B⁻¹.mulVec w j) • B.mulVec (fun r => ((Pi.single j (1 : ℤ) : Fin n → ℤ) r : ℚ)) := by
        have h1 : B.mulVec (B⁻¹.mulVec w) = w := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det), Matrix.one_mulVec]
        conv_lhs => rw [← h1]
        ext i
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hsingle : (∑ r : Fin n, B i r * ((Pi.single j (1 : ℤ) : Fin n → ℤ) r : ℚ)) = B i j := by
          simp [Pi.single_apply]
        rw [hsingle, mul_comm]
      rw [hw]
      exact Submodule.sum_mem V (fun j _ => Submodule.smul_mem V _ (hall j))
    have hdimV : Module.finrank ℚ V = m := by
      simpa using Module.finrank_eq_card_basis (Module.Basis.span hv_ind)
    have hdimTop : Module.finrank ℚ V = n := by
      rw [hV_top, finrank_top, Module.finrank_fin_fun]
    omega
  obtain ⟨j0, hj0⟩ := hex_col
  let z0 : Fin n → ℤ := Pi.single j0 1
  -- Step 2: Restrict search to a finite integer box determined by `R = archGauge T (B z0)`.
  let R : ℝ := archGauge T (B.mulVec (fun r => (z0 r : ℚ)))
  let C : ℝ := ∑ r : Fin n, ∑ j : Fin n, |Bnorm⁻¹ r j|
  let M : ℤ := max 1 (Nat.ceil (C * R) : ℤ)
  have hCR_le_M : C * R ≤ (M : ℝ) := by
    have h1 : (Nat.ceil (C * R) : ℤ) ≤ M := le_max_right (1 : ℤ) (Nat.ceil (C * R) : ℤ)
    have h2 : ((Nat.ceil (C * R) : ℤ) : ℝ) ≤ (M : ℝ) := Int.cast_le.mpr h1
    exact le_trans (Nat.le_ceil _) (by simpa using h2)
  let candidates : Finset (Fin n → ℤ) :=
    (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-M) M)).filter
      (fun z => B.mulVec (fun r => (z r : ℚ)) ∉ V)
  have hz0_mem : z0 ∈ candidates := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, hj0⟩
    rw [Finset.mem_Icc]
    have hM1 : (1 : ℤ) ≤ M := le_max_left _ _
    by_cases hi : i = j0
    · subst hi; simp [z0]; omega
    · simp [z0, hi]; omega
  -- Step 3: Minimize `archGauge` over `candidates`.
  obtain ⟨z_min, hz_min_mem, hz_box_min⟩ :=
    Finset.exists_min_image candidates
      (fun z => archGauge T (B.mulVec (fun r => (z r : ℚ)))) ⟨z0, hz0_mem⟩
  refine ⟨z_min, (Finset.mem_filter.mp hz_min_mem).2, ?_⟩
  intro z hz_not
  by_cases hleR : archGauge T (B.mulVec (fun r => (z r : ℚ))) ≤ R
  · have hz_mem : z ∈ candidates := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, hz_not⟩
      rw [Finset.mem_Icc]
      have hC_nonneg : 0 ≤ C :=
        Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
      have habs : |(z i : ℝ)| ≤ (M : ℝ) := by
        calc
          |(z i : ℝ)| ≤ C * supNorm (Bnorm.mulVec (fun s => (z s : ℝ))) :=
            abs_coord_le_of_mulVec_supNorm Bnorm hBnorm_det (fun s => (z s : ℝ)) i
          _ = C * archGauge T (B.mulVec (fun s => (z s : ℚ))) := by
            rw [archGauge, mulVec_Bnorm_eq]
          _ ≤ C * R := mul_le_mul_of_nonneg_left hleR hC_nonneg
          _ ≤ (M : ℝ) := hCR_le_M
      have habs' : |z i| ≤ M := by exact_mod_cast habs
      exact abs_le.mp habs'
    exact hz_box_min z hz_mem
  · push_neg at hleR
    exact le_trans (hz_box_min z0 hz0_mem) hleR.le

/-- Inductive construction of a greedy successive-minima prefix of length `m ≤ n`. -/
lemma exists_greedy_prefix {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hBnorm_det : (T * B.map (Rat.cast : ℚ → ℝ)).det ≠ 0) :
    ∀ (m : ℕ), m ≤ n →
      ∃ (v : Fin m → Fin n → ℚ),
        LinearIndependent ℚ v ∧
        (∀ j : Fin m, ∃ z : Fin n → ℤ, v j = B.mulVec (fun r => (z r : ℚ))) ∧
        (∀ (j : Fin m) (z : Fin n → ℤ),
          B.mulVec (fun r => (z r : ℚ)) ∉ Submodule.span ℚ (v '' {r : Fin m | r.1 < j.1}) →
          archGauge T (v j) ≤ archGauge T (B.mulVec (fun r => (z r : ℚ))))
  | 0, _ => ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0, fun j => j.elim0⟩
  | m + 1, hm => by
    obtain ⟨v_prev, hv_ind, hv_lat, hv_min⟩ :=
      exists_greedy_prefix B T hBnorm_det m (Nat.le_of_succ_le hm)
    obtain ⟨z_next, hz_not_mem, hz_min⟩ :=
      extend_greedy_step (by omega : m < n) B T hBnorm_det v_prev hv_ind
    let v_next : Fin n → ℚ := B.mulVec (fun r => (z_next r : ℚ))
    let v : Fin (m + 1) → Fin n → ℚ := Fin.snoc v_prev v_next
    have hv_ind' : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      have hg_last : g (Fin.last m) = 0 := by
        by_contra hne
        have hmem : v_next ∈ Submodule.span ℚ (Set.range v_prev) := by
          have heq : v_next = (-(g (Fin.last m))⁻¹) • ∑ i : Fin m, g i.castSucc • v_prev i := by
            have h1 : g (Fin.last m) • v_next = - ∑ i : Fin m, g i.castSucc • v_prev i := by
              have hg' : (∑ i : Fin m, g i.castSucc • v_prev i) + g (Fin.last m) • v_next = 0 := by
                simpa [v] using hg
              exact eq_neg_of_add_eq_zero_right hg'
            calc
              v_next = (g (Fin.last m))⁻¹ • (g (Fin.last m) • v_next) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
              _ = (g (Fin.last m))⁻¹ • (- ∑ i : Fin m, g i.castSucc • v_prev i) := by rw [h1]
              _ = (-(g (Fin.last m))⁻¹) • ∑ i : Fin m, g i.castSucc • v_prev i := by
                rw [smul_neg, neg_smul]
          rw [heq]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ => ?_))
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        exact hz_not_mem hmem
      have hg_prev : (∑ i : Fin m, g i.castSucc • v_prev i) = 0 := by
        simpa [v, hg_last] using hg
      have hg_cast : ∀ i : Fin m, g i.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp hv_ind (fun i => g i.castSucc) hg_prev
      intro i
      exact Fin.lastCases hg_last hg_cast i
    refine ⟨v, hv_ind', ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · exact ⟨z_next, by simp [v, v_next]⟩
      · intro j0; simpa [v] using hv_lat j0
    · intro j z hz
      refine Fin.lastCases ?_ ?_ j hz
      · intro hz_last
        have himg : v '' {r : Fin (m + 1) | r.1 < (Fin.last m).1} = Set.range v_prev := by
          ext y
          constructor
          · rintro ⟨r, hr, rfl⟩
            have hrm : r.1 < m := hr
            refine ⟨⟨r.1, hrm⟩, ?_⟩
            exact (by simp only [v, Fin.snoc_castSucc] : v_prev ⟨r.1, hrm⟩ = v (Fin.castSucc ⟨r.1, hrm⟩)).trans
              (congrArg v (show Fin.castSucc ⟨r.1, hrm⟩ = r from Fin.ext rfl))
          · rintro ⟨s, rfl⟩
            exact ⟨Fin.castSucc s, s.2, by simp [v]⟩
        rw [himg] at hz_last
        simpa [v, v_next] using hz_min z hz_last
      · intro j0 hz_j0
        have himg : v '' {r : Fin (m + 1) | r.1 < (Fin.castSucc j0).1} =
            v_prev '' {r : Fin m | r.1 < j0.1} := by
          ext y
          constructor
          · rintro ⟨r, hr, rfl⟩
            have hrm : r.1 < m := lt_trans hr j0.2
            refine ⟨⟨r.1, hrm⟩, hr, ?_⟩
            exact (by simp only [v, Fin.snoc_castSucc] : v_prev ⟨r.1, hrm⟩ = v (Fin.castSucc ⟨r.1, hrm⟩)).trans
              (congrArg v (show Fin.castSucc ⟨r.1, hrm⟩ = r from Fin.ext rfl))
          · rintro ⟨s, hs, rfl⟩
            exact ⟨Fin.castSucc s, hs, by simp [v]⟩
        rw [himg] at hz_j0
        simpa [v] using hv_min j0 z hz_j0

/-! ### Section 4.3: General greedy successive-minima theorem with product bounds -/

/-- General greedy successive-minima theorem for any rational lattice basis `B`
and real transformation `T` with `(T * B).det ≠ 0`.
Delivers both the Hermite–KZ upper bound and the Leibniz determinant lower bound on `∏ j, lam j`. -/
theorem exists_greedy_minima_bounds {n : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℚ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hBnorm_det : (T * B.map (Rat.cast : ℚ → ℝ)).det ≠ 0) :
    ∃ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
      LinearIndependent ℚ v ∧
      (∀ j : Fin n, lam j = archGauge T (v j)) ∧
      (∀ j : Fin n, 0 < lam j) ∧
      Monotone lam ∧
      (∀ j : Fin n, ∃ z : Fin n → ℤ, v j = B.mulVec (fun r => (z r : ℚ))) ∧
      (∀ (j : Fin n) (z : Fin n → ℤ),
        B.mulVec (fun r => (z r : ℚ)) ∉ Submodule.span ℚ (v '' {r : Fin n | r.1 < j.1}) →
        lam j ≤ archGauge T (B.mulVec (fun r => (z r : ℚ)))) ∧
      (∏ j : Fin n, lam j ≤
        (2 / Real.sqrt 3) ^ (n * (n - 1) / 2) * |(T * B.map (Rat.cast : ℚ → ℝ)).det|) ∧
      (|(T * B.map (Rat.cast : ℚ → ℝ)).det| / (n.factorial : ℝ) ≤ ∏ j : Fin n, lam j) := by
  classical
  let Bnorm : Matrix (Fin n) (Fin n) ℝ := T * B.map (Rat.cast : ℚ → ℝ)
  have hT_det : T.det ≠ 0 := by
    intro h0; apply hBnorm_det; rw [Matrix.det_mul, h0, zero_mul]
  have hB_det : B.det ≠ 0 := by
    intro h0
    apply hBnorm_det
    have hmap : (B.map (Rat.cast : ℚ → ℝ)).det = (B.det : ℝ) :=
      ((Rat.castHom ℝ).map_det B).symm
    rw [Matrix.det_mul, hmap, h0, Rat.cast_zero, mul_zero]
  -- 1. Build the full greedy basis `v : Fin n → Fin n → ℚ`
  obtain ⟨v, hv_ind, hv_lat, hv_min⟩ := exists_greedy_prefix B T hBnorm_det n le_rfl
  let lam : Fin n → ℝ := fun j => archGauge T (v j)
  -- 2. Positivity of `lam`
  have hlam_pos : ∀ j : Fin n, 0 < lam j := by
    intro j
    have hvj_ne : v j ≠ 0 := hv_ind.ne_zero j
    have hvj_real_ne : (fun r => (v j r : ℝ)) ≠ 0 := by
      intro h0
      apply hvj_ne
      ext r
      exact Rat.cast_eq_zero.mp (congrFun h0 r)
    exact supNorm_pos_of_ne_zero (mulVec_ne_zero_of_det_ne_zero hT_det hvj_real_ne)
  -- 3. Monotonicity of `lam`
  have hlam_mono : Monotone lam := by
    intro j1 j2 hj
    obtain ⟨z2, hz2⟩ := hv_lat j2
    have hnot : v j2 ∉ Submodule.span ℚ (v '' {r : Fin n | r.1 < j1.1}) := by
      refine not_mem_span_image_of_linearIndependent hv_ind {r : Fin n | r.1 < j1.1} j2 ?_
      change ¬ (j2.1 < j1.1)
      have hj' : j1.1 ≤ j2.1 := hj
      omega
    have hmin := hv_min j1 z2 (hz2 ▸ hnot)
    simpa [lam, ← hz2] using hmin
  -- 4. Upper bound via Module 3 (Hermite–KZ reduction) + dimension counting
  have hprod_upper :
      ∏ j : Fin n, lam j ≤ (2 / Real.sqrt 3) ^ (n * (n - 1) / 2) * |Bnorm.det| := by
    obtain ⟨Z, hZ_det, hZ_bound⟩ := hermite_kz_reduction hn Bnorm hBnorm_det
    let zCol : Fin n → Fin n → ℤ := fun j r => Z r j
    let w : Fin n → Fin n → ℚ := fun j => B.mulVec (fun r => (zCol j r : ℚ))
    -- Linear independence of `w` from `(B * Z).det ≠ 0`
    have hw_ind : LinearIndependent ℚ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let BZ : Matrix (Fin n) (Fin n) ℚ := B * Z.map (Int.cast : ℤ → ℚ)
      have hBZ_det : BZ.det ≠ 0 := by
        have hZ_map : (Z.map (Int.cast : ℤ → ℚ)).det = (Z.det : ℚ) :=
          ((Int.castRingHom ℚ).map_det Z).symm
        rw [Matrix.det_mul, hZ_map]
        exact mul_ne_zero hB_det (Int.cast_ne_zero.mpr hZ_det)
      have hmul0 : BZ.mulVec c = 0 := by
        ext i
        have hi := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, zCol,
          Matrix.mulVec, dotProduct] at hi ⊢
        rw [← hi]
        simp only [BZ, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun x _ => by ring))
      by_contra hne
      have hc_ne : c ≠ 0 := by
        intro h0; exact hne (fun j => congrFun h0 j)
      exact mulVec_ne_zero_of_det_ne_zero hBZ_det hc_ne hmul0
    -- Relation between `archGauge T (w j)` and `euclidNorm` of column `j` of `Bnorm * Z`
    have hw_norm_le : ∀ j : Fin n,
        archGauge T (w j) ≤ euclidNorm ((Bnorm * Z.map (Int.cast : ℤ → ℝ)).transpose j) := by
      intro j
      have hvec : T.mulVec (fun r => (w j r : ℝ)) =
          (Bnorm * Z.map (Int.cast : ℤ → ℝ)).transpose j := by
        rw [show w j = B.mulVec (fun r => (zCol j r : ℚ)) from rfl, mulVec_Bnorm_eq]
        ext i
        change (Bnorm.mulVec (fun s => (zCol j s : ℝ))) i =
          (Bnorm * Z.map (Int.cast : ℤ → ℝ)).transpose j i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
          Matrix.map_apply, zCol]
      rw [archGauge, hvec]
      exact supNorm_le_euclidNorm _
    -- Sort `w` by increasing `archGauge T`
    let σ : Equiv.Perm (Fin n) := Tuple.sort (fun j : Fin n => archGauge T (w j))
    have hσ_mono : Monotone (fun j : Fin n => archGauge T (w (σ j))) :=
      Tuple.monotone_sort (fun j : Fin n => archGauge T (w j))
    -- Dimension-counting comparison: `lam j ≤ archGauge T (w (σ j))` for every `j`
    have hlam_le_w : ∀ j : Fin n, lam j ≤ archGauge T (w (σ j)) := by
      intro j
      let Vj : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (v '' {r : Fin n | r.1 < j.1})
      have hex_out : ∃ r : Fin n, r ≤ j ∧ w (σ r) ∉ Vj := by
        by_contra hall
        push_neg at hall
        -- `Vj` has dimension `j.1`
        let vPrefix : Fin j.1 → Fin n → ℚ := fun r => v ⟨r.1, lt_trans r.2 j.2⟩
        have hvPrefix_ind : LinearIndependent ℚ vPrefix :=
          hv_ind.comp (fun r : Fin j.1 => ⟨r.1, lt_trans r.2 j.2⟩)
            (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
        have hrange_Vj : Set.range vPrefix = v '' {r : Fin n | r.1 < j.1} := by
          ext y
          constructor
          · rintro ⟨r, rfl⟩
            exact ⟨⟨r.1, lt_trans r.2 j.2⟩, r.2, rfl⟩
          · rintro ⟨r, hr, rfl⟩
            exact ⟨⟨r.1, hr⟩, rfl⟩
        let bVj : Module.Basis (Fin j.1) ℚ Vj :=
          (Module.Basis.span hvPrefix_ind).map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℚ) hrange_Vj))
        haveI : Module.Finite ℚ Vj := Module.Finite.of_basis bVj
        have hdim_Vj : Module.finrank ℚ Vj = j.1 := by
          simpa using Module.finrank_eq_card_basis bVj
        -- Meanwhile `j.1 + 1` linearly independent vectors `w (σ 0), ..., w (σ j)` lie inside `Vj`
        let idx : Fin (j.1 + 1) → Fin n := fun r => σ ⟨r.1, by omega⟩
        have hidx_inj : Function.Injective idx := by
          intro a b hab
          have h1 := σ.injective hab
          exact Fin.ext (by simpa using congrArg Fin.val h1)
        let wSub : Fin (j.1 + 1) → Vj := fun r =>
          ⟨w (idx r), hall ⟨r.1, by omega⟩ (Fin.le_def.mpr (Nat.le_of_lt_succ r.2))⟩
        have hwSub_ind : LinearIndependent ℚ wSub := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hc_val : (∑ r : Fin (j.1 + 1), c r • w (idx r)) = 0 := by
            have h1 := congrArg Subtype.val hc
            simpa [wSub, AddSubmonoidClass.coe_finset_sum] using h1
          exact Fintype.linearIndependent_iff.mp (hw_ind.comp idx hidx_inj) c hc_val
        have hdim_wSub : Module.finrank ℚ (Submodule.span ℚ (Set.range wSub)) = j.1 + 1 := by
          simpa using Module.finrank_eq_card_basis (Module.Basis.span hwSub_ind)
        have hle_dim : Module.finrank ℚ (Submodule.span ℚ (Set.range wSub)) ≤ Module.finrank ℚ Vj :=
          Submodule.finrank_le _
        omega
      obtain ⟨r, hr_le, hr_not⟩ := hex_out
      exact le_trans (hv_min j (zCol (σ r)) hr_not) (hσ_mono hr_le)
    calc
      ∏ j : Fin n, lam j
          ≤ ∏ j : Fin n, euclidNorm ((Bnorm * Z.map (Int.cast : ℤ → ℝ)).transpose (σ j)) :=
            Finset.prod_le_prod (fun j _ => (hlam_pos j).le)
              (fun j _ => le_trans (hlam_le_w j) (hw_norm_le (σ j)))
      _ = ∏ j : Fin n, euclidNorm ((Bnorm * Z.map (Int.cast : ℤ → ℝ)).transpose j) :=
            Equiv.prod_comp σ (fun j => euclidNorm ((Bnorm * Z.map (Int.cast : ℤ → ℝ)).transpose j))
      _ ≤ (2 / Real.sqrt 3) ^ (n * (n - 1) / 2) * |Bnorm.det| := hZ_bound
  -- 5. Lower bound via Leibniz determinant expansion
  have hprod_lower : |Bnorm.det| / (n.factorial : ℝ) ≤ ∏ j : Fin n, lam j := by
    choose u hu using hv_lat
    let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun r j => u j r)
    let V : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun r j => v j r)
    have hV_eq : V = B * U.map (Int.cast : ℤ → ℚ) := by
      ext r j
      have hr := congrFun (hu j) r
      simpa [V, U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hr
    -- `V.det ≠ 0` since `v` is a basis of `Fin n → ℚ`
    have hV_det : V.det ≠ 0 := by
      let bSpan : Module.Basis (Fin n) ℚ (Submodule.span ℚ (Set.range v)) :=
        Module.Basis.span hv_ind
      have hspan_top : Submodule.span ℚ (Set.range v) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [Module.finrank_eq_card_basis bSpan, Fintype.card_fin, Module.finrank_fin_fun])
      let W : Matrix (Fin n) (Fin n) ℚ :=
        Matrix.of (fun j s => bSpan.repr ⟨Pi.single s (1 : ℚ), hspan_top ▸ Submodule.mem_top⟩ j)
      have hVW : V * W = 1 := by
        ext r s
        have hrep : (∑ j : Fin n, W j s • v j) = Pi.single s (1 : ℚ) := by
          have h1 := congrArg Subtype.val
            (bSpan.sum_repr ⟨Pi.single s (1 : ℚ), hspan_top ▸ Submodule.mem_top⟩)
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          simpa only [W, Matrix.of_apply, bSpan, Submodule.coe_smul_of_tower, Module.Basis.span_apply] using h1
        have hr := congrFun hrep r
        simpa [V, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, mul_comm, eq_comm] using hr
      have hdet1 : V.det * W.det = 1 := by
        rw [← Matrix.det_mul, hVW, Matrix.det_one]
      intro h0
      rw [h0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    have hU_det : U.det ≠ 0 := by
      intro h0
      apply hV_det
      have hU_map : (U.map (Int.cast : ℤ → ℚ)).det = (U.det : ℚ) :=
        ((Int.castRingHom ℚ).map_det U).symm
      rw [hV_eq, Matrix.det_mul, hU_map, h0, Int.cast_zero, mul_zero]
    have hU_abs_ge : (1 : ℝ) ≤ |(U.det : ℝ)| := by
      have h1_int : (1 : ℤ) ≤ |U.det| := by
        rcases lt_or_gt_of_ne hU_det with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast h1_int
    let M : Matrix (Fin n) (Fin n) ℝ := T * V.map (Rat.cast : ℚ → ℝ)
    have hM_eq : M = Bnorm * U.map (Int.cast : ℤ → ℝ) := by
      have hV_map : V.map (Rat.cast : ℚ → ℝ) =
          B.map (Rat.cast : ℚ → ℝ) * U.map (Int.cast : ℤ → ℝ) := by
        rw [hV_eq]
        ext i j
        simp [Matrix.mul_apply]
      rw [show M = T * V.map (Rat.cast : ℚ → ℝ) from rfl, hV_map, Matrix.mul_assoc]
    have hM_det_ge : |Bnorm.det| ≤ |M.det| := by
      have hU_real : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
        ((Int.castRingHom ℝ).map_det U).symm
      rw [hM_eq, Matrix.det_mul Bnorm, abs_mul, hU_real]
      exact le_mul_of_one_le_right (abs_nonneg _) hU_abs_ge
    have hM_entry : ∀ i j : Fin n, |M i j| ≤ lam j := by
      intro i j
      have hcol : M i j = (T.mulVec (fun r => (v j r : ℝ))) i := by
        simp [M, V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol]
      exact abs_le_supNorm (T.mulVec (fun r => (v j r : ℝ))) i
    have hM_det_le : |M.det| ≤ (n.factorial : ℝ) * ∏ j : Fin n, lam j := by
      calc
        |M.det| = |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ j : Fin n, M (σ j) j| := by
              rw [Matrix.det_apply]
        _ ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ j : Fin n, M (σ j) j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, |M (σ j) j| := by
              refine Finset.sum_congr rfl (fun σ _ => ?_)
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
              · rw [Units.smul_def, h, Units.val_one, one_zsmul, Finset.abs_prod]
              · rw [Units.smul_def, h, Units.val_neg, Units.val_one, neg_smul, one_zsmul,
                  abs_neg, Finset.abs_prod]
        _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ j : Fin n, lam j := by
              refine Finset.sum_le_sum (fun σ _ => ?_)
              exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hM_entry (σ j) j)
        _ = (n.factorial : ℝ) * ∏ j : Fin n, lam j := by
              simp [Fintype.card_perm, Fintype.card_fin]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    exact (div_le_iff₀ hfac_pos).mpr (by rw [mul_comm]; exact le_trans hM_det_ge hM_det_le)
  exact ⟨v, lam, hv_ind, fun _ => rfl, hlam_pos, hlam_mono, hv_lat, hv_min, hprod_upper, hprod_lower⟩

/-! ### Section 4.4: Bridge to `T = diagonal(Q^(-e_tilde)) * L_inf` and `Λ(Q)` -/

lemma archGauge_T_le_iff {n : ℕ} (hn : 1 ≤ n)
    (L_inf : Matrix (Fin n) (Fin n) ℝ) (e_tilde : Fin n → ℝ)
    (Q : ℕ) (hQ : 2 ≤ Q) (y : Fin n → ℚ) (c : ℝ) :
    archGauge (Matrix.diagonal (fun i => (Q : ℝ) ^ (-e_tilde i)) * L_inf) y ≤ c ↔
      ∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| ≤ c * (Q : ℝ) ^ (e_tilde i) := by
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  rw [archGauge, supNorm_le_iff hn]
  refine forall_congr' (fun i => ?_)
  have hcoord :
      ((Matrix.diagonal (fun j => (Q : ℝ) ^ (-e_tilde j)) * L_inf).mulVec (fun r => (y r : ℝ))) i =
        (Q : ℝ) ^ (-e_tilde i) * (L_inf.mulVec (fun r => (y r : ℝ))) i := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hpos : 0 < (Q : ℝ) ^ (e_tilde i) := Real.rpow_pos_of_pos hQ0 _
  have hneg_pos : 0 < (Q : ℝ) ^ (-e_tilde i) := Real.rpow_pos_of_pos hQ0 _
  have hcancel : (Q : ℝ) ^ (-e_tilde i) * (Q : ℝ) ^ (e_tilde i) = 1 := by
    rw [← Real.rpow_add hQ0, neg_add_cancel, Real.rpow_zero]
  rw [hcoord, abs_mul, abs_of_pos hneg_pos]
  constructor
  · intro h
    calc
      |L_inf.mulVec (fun r => (y r : ℝ)) i|
          = ((Q : ℝ) ^ (-e_tilde i) * |L_inf.mulVec (fun r => (y r : ℝ)) i|) * (Q : ℝ) ^ (e_tilde i) := by
              rw [mul_right_comm, hcancel, one_mul]
      _ ≤ c * (Q : ℝ) ^ (e_tilde i) := mul_le_mul_of_nonneg_right h hpos.le
  · intro h
    calc
      (Q : ℝ) ^ (-e_tilde i) * |L_inf.mulVec (fun r => (y r : ℝ)) i|
          ≤ (Q : ℝ) ^ (-e_tilde i) * (c * (Q : ℝ) ^ (e_tilde i)) :=
            mul_le_mul_of_nonneg_left h hneg_pos.le
      _ = c := by rw [← mul_assoc, mul_comm ((Q : ℝ) ^ (-e_tilde i)) c, mul_assoc, hcancel, mul_one]

lemma archGauge_T_lt_iff {n : ℕ} (hn : 1 ≤ n)
    (L_inf : Matrix (Fin n) (Fin n) ℝ) (e_tilde : Fin n → ℝ)
    (Q : ℕ) (hQ : 2 ≤ Q) (y : Fin n → ℚ) (c : ℝ) :
    archGauge (Matrix.diagonal (fun i => (Q : ℝ) ^ (-e_tilde i)) * L_inf) y < c ↔
      ∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < c * (Q : ℝ) ^ (e_tilde i) := by
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  rw [archGauge, supNorm_lt_iff hn]
  refine forall_congr' (fun i => ?_)
  have hcoord :
      ((Matrix.diagonal (fun j => (Q : ℝ) ^ (-e_tilde j)) * L_inf).mulVec (fun r => (y r : ℝ))) i =
        (Q : ℝ) ^ (-e_tilde i) * (L_inf.mulVec (fun r => (y r : ℝ))) i := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hpos : 0 < (Q : ℝ) ^ (e_tilde i) := Real.rpow_pos_of_pos hQ0 _
  have hneg_pos : 0 < (Q : ℝ) ^ (-e_tilde i) := Real.rpow_pos_of_pos hQ0 _
  have hcancel : (Q : ℝ) ^ (-e_tilde i) * (Q : ℝ) ^ (e_tilde i) = 1 := by
    rw [← Real.rpow_add hQ0, neg_add_cancel, Real.rpow_zero]
  rw [hcoord, abs_mul, abs_of_pos hneg_pos]
  constructor
  · intro h
    calc
      |L_inf.mulVec (fun r => (y r : ℝ)) i|
          = ((Q : ℝ) ^ (-e_tilde i) * |L_inf.mulVec (fun r => (y r : ℝ)) i|) * (Q : ℝ) ^ (e_tilde i) := by
              rw [mul_right_comm, hcancel, one_mul]
      _ < c * (Q : ℝ) ^ (e_tilde i) := mul_lt_mul_of_pos_right h hpos
  · intro h
    calc
      (Q : ℝ) ^ (-e_tilde i) * |L_inf.mulVec (fun r => (y r : ℝ)) i|
          < (Q : ℝ) ^ (-e_tilde i) * (c * (Q : ℝ) ^ (e_tilde i)) :=
            mul_lt_mul_of_pos_left h hneg_pos
      _ = c := by rw [← mul_assoc, mul_comm ((Q : ℝ) ^ (-e_tilde i)) c, mul_assoc, hcancel, mul_one]

/-- Master output of Module 4 specialized to the `S`-adic lattice `Λ(Q)`. -/
theorem exists_sAdic_greedy_minima
    {n : ℕ} (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ) (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (Q : ℕ) (hQ : 2 ≤ Q) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) +
        (-(((∑ j : Fin n, e_inf j) + ∑ p ∈ S, ∑ j : Fin n, e_p p j : ℚ) : ℝ)) / (n : ℝ)
    let T : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun i => (Q : ℝ) ^ (-e_tilde i)) * L_inf
    ∃ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
      LinearIndependent ℚ v ∧
      (∀ j : Fin n, 0 < lam j) ∧
      Monotone lam ∧
      (∏ j : Fin n, lam j ≤
        (2 / Real.sqrt 3) ^ (n * (n - 1) / 2) * ∏ p ∈ S, (p : ℝ) ^ n) ∧
      ((n.factorial : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) ≤ lam ⟨n - 1, by omega⟩) ∧
      (∀ j : Fin n, InSAdicLattice S hS L_p e_p Q (v j)) ∧
      (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) ∧
      (∀ y : Fin n → ℚ, InSAdicLattice S hS L_p e_p Q y → y ≠ 0 →
        lam ⟨0, by omega⟩ ≤ archGauge T y) ∧
      (∀ (k : ℕ) (hkn : k < n) (y : Fin n → ℚ),
        InSAdicLattice S hS L_p e_p Q y →
        (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
        y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) := by
  intro e_tilde T
  obtain ⟨B, hB_mem, hdet_ge, hdet_le⟩ :=
    exists_sAdic_basis_and_det_bounds hn S hS L_inf hL_inf_det L_p hL_p_det e_inf e_p Q hQ
  have hBnorm_det : (T * B.map (Rat.cast : ℚ → ℝ)).det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_ge
    linarith
  obtain ⟨v, lam, hv_ind, hlam_eq, hlam_pos, hlam_mono, hv_lat, hv_min, hprod_upper, hprod_lower⟩ :=
    exists_greedy_minima_bounds (by omega : 1 ≤ n) B T hBnorm_det
  have hcoeff_nonneg : 0 ≤ (2 / Real.sqrt 3 : ℝ) ^ (n * (n - 1) / 2) :=
    pow_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg 3)) _
  -- Lower bound on `lam ⟨n - 1, _⟩` from `(n!)⁻¹ ≤ ∏ j, lam j ≤ (lam (n - 1))^n`
  have hlam_last : (n.factorial : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) ≤ lam ⟨n - 1, by omega⟩ := by
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hinv_le : (n.factorial : ℝ)⁻¹ ≤ (lam ⟨n - 1, by omega⟩) ^ n := by
      calc
        (n.factorial : ℝ)⁻¹ = 1 / (n.factorial : ℝ) := (one_div (n.factorial : ℝ)).symm
        _ ≤ |(T * B.map (Rat.cast : ℚ → ℝ)).det| / (n.factorial : ℝ) :=
              div_le_div_of_nonneg_right hdet_ge hfac_pos.le
        _ ≤ ∏ j : Fin n, lam j := hprod_lower
        _ ≤ ∏ _j : Fin n, lam ⟨n - 1, by omega⟩ :=
              Finset.prod_le_prod (fun j _ => (hlam_pos j).le)
                (fun j _ => hlam_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)))
        _ = (lam ⟨n - 1, by omega⟩) ^ n := by simp
    have hrpow_le : ((n.factorial : ℝ)⁻¹) ^ ((1 : ℝ) / (n : ℝ)) ≤
        ((lam ⟨n - 1, by omega⟩) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hfac_pos.le) hinv_le (div_nonneg zero_le_one hn_pos.le)
    have hlhs : ((n.factorial : ℝ)⁻¹) ^ ((1 : ℝ) / (n : ℝ)) =
        (n.factorial : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) := by
      rw [Real.inv_rpow hfac_pos.le, ← Real.rpow_neg hfac_pos.le, neg_div]
    have hrhs : ((lam ⟨n - 1, by omega⟩) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = lam ⟨n - 1, by omega⟩ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_pos ⟨n - 1, by omega⟩).le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rwa [hlhs, hrhs] at hrpow_le
  refine ⟨v, lam, hv_ind, hlam_pos, hlam_mono, ?_, hlam_last, ?_, ?_, ?_, ?_⟩
  · exact le_trans hprod_upper (mul_le_mul_of_nonneg_left hdet_le hcoeff_nonneg)
  · intro j
    exact (hB_mem (v j)).mpr (hv_lat j)
  · intro j
    exact (archGauge_T_le_iff (by omega : 1 ≤ n) L_inf e_tilde Q hQ (v j) (lam j)).mp
      (le_of_eq (hlam_eq j).symm)
  · intro y hy_lat hy_ne
    obtain ⟨z, rfl⟩ := (hB_mem y).mp hy_lat
    apply hv_min ⟨0, by omega⟩ z
    have hempty : {r : Fin n | r.1 < (⟨0, by omega⟩ : Fin n).1} = ∅ := by
      ext r; simp
    rw [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
    exact hy_ne
  · intro k hkn y hy_lat hlt
    obtain ⟨z, rfl⟩ := (hB_mem y).mp hy_lat
    have hgauge_lt : archGauge T (B.mulVec (fun r => (z r : ℚ))) < lam ⟨k, hkn⟩ :=
      (archGauge_T_lt_iff (by omega : 1 ≤ n) L_inf e_tilde Q hQ _ _).mpr hlt
    by_contra hnot
    exact not_le_of_gt hgauge_lt (hv_min ⟨k, hkn⟩ z hnot)

/-! ===== M5_DavenportGap.lean ===== -/

/-! ### Section 5.1: Telescoping product and purely real Davenport gap lemma -/

/-- Telescoping product of consecutive ratios over `Finset.Ico a b`. -/
lemma prod_Ico_div_succ (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hg : ∀ j, a ≤ j → j ≤ b → g j ≠ 0) :
    ∏ j ∈ Finset.Ico a b, (g (j + 1) / g j) = g b / g a := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [div_self (hg a le_rfl le_rfl)]
  | succ k hak ih =>
    rw [Finset.prod_Ico_succ_top hak, ih (fun j hj1 hj2 => hg j hj1 (Nat.le_succ_of_le hj2))]
    rw [mul_comm]
    exact div_mul_div_cancel₀ (hg k hak (Nat.le_succ k))

/-- Purely real Davenport pigeonhole lemma:
if a positive monotone sequence `lam : Fin n → ℝ` starts at `lam 0 ≤ τ` and ends at
`lam (n - 1) ≥ M > τ > 0`, there is a split index `1 ≤ k < n` with `τ < lam k` and
`lam k / lam (k - 1) ≥ (M / τ) ^ (1 / (n - 1))`. -/
lemma exists_davenport_gap {n : ℕ} (hn : 2 ≤ n)
    (lam : Fin n → ℝ) (hlam_pos : ∀ j : Fin n, 0 < lam j) (hlam_mono : Monotone lam)
    (τ M : ℝ) (hτ_pos : 0 < τ) (hM_pos : 0 < M)
    (h0 : lam ⟨0, by omega⟩ ≤ τ)
    (hτ_lt_M : τ < M)
    (hlast : M ≤ lam ⟨n - 1, by omega⟩) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      τ < lam ⟨k, hkn⟩ ∧
      (M / τ) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩ := by
  classical
  -- Step 1: Maximum index `m` with `lam m ≤ τ`
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => lam j ≤ τ)
  have hA_ne : A.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  let mFin : Fin n := A.max' hA_ne
  let m : ℕ := mFin.1
  have hm_le_τ : lam mFin ≤ τ := (Finset.mem_filter.mp (Finset.max'_mem A hA_ne)).2
  have hm_lt : m < n - 1 := by
    by_contra hge
    have hm_lt_n : m < n := mFin.isLt
    have hm_eq : mFin = ⟨n - 1, by omega⟩ := Fin.ext (by change m = n - 1; omega)
    rw [hm_eq] at hm_le_τ
    linarith
  have hgt_after_m : ∀ j : Fin n, m < j.1 → τ < lam j := by
    intro j hj
    by_contra hle
    push_neg at hle
    have hj_mem : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
    have hj_le : j ≤ mFin := Finset.le_max' A j hj_mem
    have : j.1 ≤ m := hj_le
    omega
  -- Step 2: Telescope `lam (n - 1) / lam m` over `I = Ico m (n - 1)`
  let g : ℕ → ℝ := fun j => if hj : j < n then lam ⟨j, hj⟩ else 1
  have hg_ne : ∀ j, m ≤ j → j ≤ n - 1 → g j ≠ 0 := by
    intro j _ hj2
    have hjn : j < n := by omega
    simp only [g, hjn, ↓reduceDIte]
    exact (hlam_pos ⟨j, hjn⟩).ne'
  let I : Finset ℕ := Finset.Ico m (n - 1)
  have hI_ne : I.Nonempty := ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, hm_lt⟩⟩
  have htelescope : ∏ j ∈ I, (g (j + 1) / g j) = lam ⟨n - 1, by omega⟩ / lam mFin := by
    rw [prod_Ico_div_succ g m (n - 1) (Nat.le_of_lt hm_lt) hg_ne]
    have hgn : g (n - 1) = lam ⟨n - 1, by omega⟩ := by
      simp [g, show n - 1 < n by omega]
    have hgm : g m = lam mFin := by
      have hm_lt_n : m < n := mFin.2
      simp only [g, hm_lt_n, ↓reduceDIte]
      rfl
    rw [hgn, hgm]
  have hprod_ge : M / τ ≤ ∏ j ∈ I, (g (j + 1) / g j) := by
    rw [htelescope]
    calc
      M / τ ≤ M / lam mFin := div_le_div_of_nonneg_left hM_pos.le (hlam_pos mFin) hm_le_τ
      _ ≤ lam ⟨n - 1, by omega⟩ / lam mFin := div_le_div_of_nonneg_right hlast (hlam_pos mFin).le
  -- Step 3: Pick `j0 ∈ I` maximizing `g (j + 1) / g j`
  obtain ⟨j0, hj0_mem, hj0_max⟩ := Finset.exists_max_image I (fun j => g (j + 1) / g j) hI_ne
  have hj0_bounds := Finset.mem_Ico.mp hj0_mem
  let k : ℕ := j0 + 1
  have hk1 : 1 ≤ k := by omega
  have hkn : k < n := by omega
  have hj0_eq : k - 1 = j0 := by omega
  let R : ℝ := lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩
  have hR_eq : g (j0 + 1) / g j0 = R := by
    have hj0_n : j0 < n := by omega
    have hj0_succ_n : j0 + 1 < n := by omega
    simp only [g, hj0_n, hj0_succ_n, ↓reduceDIte, R]
    congr 1 <;> exact congrArg lam (Fin.ext (by simp [k]))
  have hR_ge_one : 1 ≤ R := by
    have hle : lam ⟨k - 1, by omega⟩ ≤ lam ⟨k, hkn⟩ :=
      hlam_mono (Fin.mk_le_mk.mpr (Nat.sub_le k 1))
    exact (one_le_div (hlam_pos ⟨k - 1, by omega⟩)).mpr hle
  have hcard_le : I.card ≤ n - 1 := by
    rw [Nat.card_Ico]
    omega
  have hpow_ge : M / τ ≤ R ^ (n - 1) := by
    calc
      M / τ ≤ ∏ j ∈ I, (g (j + 1) / g j) := hprod_ge
      _ ≤ ∏ _j ∈ I, R := by
            refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
            · have hjb := Finset.mem_Ico.mp hj
              have hjn : j < n := by omega
              have hjs : j + 1 < n := by omega
              simp only [g, hjn, hjs, ↓reduceDIte]
              exact div_nonneg (hlam_pos _).le (hlam_pos _).le
            · rw [← hR_eq]
              exact hj0_max j hj
      _ = R ^ I.card := by simp
      _ ≤ R ^ (n - 1) := pow_le_pow_right₀ hR_ge_one hcard_le
  -- Step 4: Take the `(n - 1)`-th root
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hroot : (M / τ) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ R := by
    have h1 := Real.rpow_le_rpow (div_nonneg hM_pos.le hτ_pos.le) hpow_ge
      (div_nonneg zero_le_one hn1_pos.le)
    have h2 : (R ^ (n - 1)) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hR_ge_one),
        mul_one_div_cancel hn1_pos.ne', Real.rpow_one]
    rwa [h2] at h1
  refine ⟨k, hk1, hkn, hgt_after_m ⟨k, hkn⟩ (show m < k by omega), hroot⟩

/-! ### Section 5.2: Final theorem `s_adic_davenport_minima_reduction` -/

theorem s_adic_davenport_minima_reduction_proof
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η) :
    ∃ (H1 : ℕ) (C0 c1 δ1 : ℝ),
      2 ≤ H1 ∧ 0 < C0 ∧ 0 < c1 ∧ 0 < δ1 ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        H1 ≤ Finset.univ.sup (fun j => (x j).natAbs) →
        (∀ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i| ≤
          ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin n, ‖(L_p p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
            ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_p p i : ℝ)) →
        let Q : ℕ := Finset.univ.sup (fun j => (x j).natAbs)
        let e_tilde : Fin n → ℝ := fun i =>
          (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
        ∃ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v ∧
          (∀ j : Fin n, 0 < lam j) ∧
          Monotone lam ∧
          (∏ j : Fin n, lam j ≤ C0) ∧
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) ∧
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) ∧
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) ∧
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) ∧
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) := by
  clear hL_inf_alg hL_p_alg
  -- Positivity of basic parameters
  have hη_real : (0 : ℝ) < (η : ℝ) := Rat.cast_pos.mpr hη
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  -- Global constants independent of `x` and `Q`
  let C0 : ℝ := (2 / Real.sqrt 3) ^ (n * (n - 1) / 2) * ∏ p ∈ S, (p : ℝ) ^ n
  let c1 : ℝ := (n.factorial : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)))
  let δ1 : ℝ := (η : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
  let H1 : ℕ := max 2 (Nat.floor ((n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ))) + 1)
  have hH1_ge_2 : 2 ≤ H1 := le_max_left 2 _
  have hC0_pos : 0 < C0 := by
    refine mul_pos (pow_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) _) ?_
    exact Finset.prod_pos (fun p hp => pow_pos (Nat.cast_pos.mpr (hS p hp).pos) n)
  have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos hfac_pos _
  have hδ1_pos : 0 < δ1 := div_pos hη_real (mul_pos hn_pos hn1_pos)
  refine ⟨H1, C0, c1, δ1, hH1_ge_2, hC0_pos, hc1_pos, hδ1_pos, ?_⟩
  intro x hx_ne hH1_le_Q hx_inf hx_padic
  intro Q e_tilde
  have hQ_ge_2 : 2 ≤ Q := le_trans hH1_ge_2 hH1_le_Q
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge_one : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  -- Invoke Module 4 to obtain the greedy successive-minima basis `(v, lam)`
  let T : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i => (Q : ℝ) ^ (-e_tilde i)) * L_inf
  obtain ⟨v, lam, hv_ind, hlam_pos, hlam_mono, hprod_le, hlam_last, hv_lat, hv_inf, hlam0_le, htrap⟩ :=
    exists_sAdic_greedy_minima hn S hS L_inf hL_inf_det L_p hL_p_det e_inf e_p Q hQ_ge_2
  -- Show that `x` (cast to `ℚ^n`) witnesses `lam 0 ≤ Q^(-η / n)`
  let xQ : Fin n → ℚ := fun r => (x r : ℚ)
  have hxQ_ne : xQ ≠ 0 := by
    intro h0
    apply hx_ne
    ext r
    exact Int.cast_eq_zero.mp (congrFun h0 r)
  have hxQ_lat : InSAdicLattice S hS L_p e_p Q xQ := by
    refine ⟨⟨1, Nat.one_pos, fun q hq hdvd => (hq.not_dvd_one hdvd).elim,
      fun r => ⟨x r, by simp [xQ]⟩⟩, ?_⟩
    intro p hp
    haveI : Fact p.Prime := ⟨hS p hp⟩
    intro i
    have hvec_p : (fun r => (xQ r : ℚ_[p])) = (fun r => (x r : ℚ_[p])) := by
      ext r; simp [xQ]
    rw [hvec_p]
    exact hx_padic p hp i
  let τ : ℝ := (Q : ℝ) ^ (-(η : ℝ) / (n : ℝ))
  let M : ℝ := (n.factorial : ℝ) ^ (-(1 : ℝ) / (n : ℝ))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hQ_pos _
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hfac_pos _
  have hgauge_xQ : archGauge T xQ ≤ τ := by
    rw [archGauge_T_le_iff (by omega : 1 ≤ n) L_inf e_tilde Q hQ_ge_2 xQ τ]
    intro i
    have hvec_R : (fun r => (xQ r : ℝ)) = (fun r => (x r : ℝ)) := by
      ext r; simp [xQ]
    rw [hvec_R]
    have hexp_le : (e_inf i : ℝ) ≤ -(η : ℝ) / (n : ℝ) + e_tilde i := by
      have hsum_R : (((∑ j : Fin n, e_inf j) + ∑ p ∈ S, ∑ j : Fin n, e_p p j : ℚ) : ℝ) ≤ -(η : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hsum
      have hdiv_le : (η : ℝ) / (n : ℝ) ≤
          (-(((∑ j : Fin n, e_inf j) + ∑ p ∈ S, ∑ j : Fin n, e_p p j : ℚ) : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hneg_div : -(η : ℝ) / (n : ℝ) = -((η : ℝ) / (n : ℝ)) := by ring
      simp only [e_tilde]
      linarith
    have hrpow_le : (Q : ℝ) ^ (e_inf i : ℝ) ≤ τ * (Q : ℝ) ^ (e_tilde i) := by
      calc
        (Q : ℝ) ^ (e_inf i : ℝ)
            ≤ (Q : ℝ) ^ (-(η : ℝ) / (n : ℝ) + e_tilde i) :=
              Real.rpow_le_rpow_of_exponent_le hQ_ge_one hexp_le
        _ = τ * (Q : ℝ) ^ (e_tilde i) := Real.rpow_add hQ_pos _ _
    exact le_trans (hx_inf i) hrpow_le
  have hlam0_le_τ : lam ⟨0, by omega⟩ ≤ τ := le_trans (hlam0_le xQ hxQ_lat hxQ_ne) hgauge_xQ
  -- Show `τ < M` from `Q ≥ H1 > (n!)^(1 / η)`
  have hQ_gt_fac : (n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ)) < (Q : ℝ) := by
    have h1 : (n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ)) <
        (Nat.floor ((n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : Nat.floor ((n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ))) + 1 ≤ Q :=
      le_trans (le_max_right 2 _) hH1_le_Q
    have h2' : (Nat.floor ((n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ))) : ℝ) + 1 ≤ (Q : ℝ) := by
      exact_mod_cast h2
    exact lt_of_lt_of_le h1 h2'
  have hτ_lt_M : τ < M := by
    have hη_div_n_pos : 0 < (η : ℝ) / (n : ℝ) := div_pos hη_real hn_pos
    have hpow_lt :
        ((n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ))) ^ ((η : ℝ) / (n : ℝ)) <
          (Q : ℝ) ^ ((η : ℝ) / (n : ℝ)) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hfac_pos.le _) hQ_gt_fac hη_div_n_pos
    have hlhs_eq :
        ((n.factorial : ℝ) ^ ((1 : ℝ) / (η : ℝ))) ^ ((η : ℝ) / (n : ℝ)) =
          (n.factorial : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [← Real.rpow_mul hfac_pos.le]
      congr 1
      calc
        ((1 : ℝ) / (η : ℝ)) * ((η : ℝ) / (n : ℝ))
            = ((η : ℝ) / (η : ℝ)) / (n : ℝ) := by ring
        _ = (1 : ℝ) / (n : ℝ) := by rw [div_self hη_real.ne']
    rw [hlhs_eq] at hpow_lt
    have hinv_lt : ((Q : ℝ) ^ ((η : ℝ) / (n : ℝ)))⁻¹ <
        ((n.factorial : ℝ) ^ ((1 : ℝ) / (n : ℝ)))⁻¹ :=
      (inv_lt_inv₀ (Real.rpow_pos_of_pos hQ_pos _) (Real.rpow_pos_of_pos hfac_pos _)).mpr hpow_lt
    have hτ_eq : ((Q : ℝ) ^ ((η : ℝ) / (n : ℝ)))⁻¹ = τ := by
      rw [← Real.rpow_neg hQ_pos.le]
      congr 1
      ring
    have hM_eq : ((n.factorial : ℝ) ^ ((1 : ℝ) / (n : ℝ)))⁻¹ = M := by
      rw [← Real.rpow_neg hfac_pos.le]
      congr 1
      ring
    rwa [hτ_eq, hM_eq] at hinv_lt
  -- Apply the Davenport pigeonhole gap lemma
  obtain ⟨k, hk1, hkn, hk_gt, hk_gap⟩ :=
    exists_davenport_gap hn lam hlam_pos hlam_mono τ M hτ_pos hM_pos hlam0_le_τ hτ_lt_M hlam_last
  have hgap_eq : (M / τ) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) = c1 * (Q : ℝ) ^ δ1 := by
    have hM_div_τ : M / τ =
        (n.factorial : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) * (Q : ℝ) ^ ((η : ℝ) / (n : ℝ)) := by
      simp only [M, τ, div_eq_mul_inv]
      congr 1
      rw [← Real.rpow_neg hQ_pos.le]
      congr 1
      ring
    rw [hM_div_τ, Real.mul_rpow (Real.rpow_nonneg hfac_pos.le _) (Real.rpow_nonneg hQ_pos.le _),
      ← Real.rpow_mul hfac_pos.le, ← Real.rpow_mul hQ_pos.le]
    simp only [c1, δ1]
    congr 1
    · congr 1; rw [div_mul_div_comm, mul_one]
    · congr 1; rw [div_mul_div_comm, mul_one]
  rw [hgap_eq] at hk_gap
  -- Assemble all 10 conjuncts
  refine ⟨v, lam, k, hk1, hkn, hv_ind, hlam_pos, hlam_mono, hprod_le, hk_gt, hk_gap, ?_, hv_inf, ?_, ?_⟩
  · intro j
    exact (hv_lat j).1
  · intro p hp
    haveI : Fact p.Prime := ⟨hS p hp⟩
    intro j i
    exact (hv_lat j).2 p hp i
  · intro y hy_sint hy_padic hy_inf
    exact htrap k hkn y ⟨hy_sint, hy_padic⟩ hy_inf

end SubspaceTheorem

theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η) :
    ∃ (H1 : ℕ) (C0 c1 δ1 : ℝ),
      2 ≤ H1 ∧ 0 < C0 ∧ 0 < c1 ∧ 0 < δ1 ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        H1 ≤ Finset.univ.sup (fun j => (x j).natAbs) →
        (∀ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i| ≤
          ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin n, ‖(L_p p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
            ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_p p i : ℝ)) →
        let Q : ℕ := Finset.univ.sup (fun j => (x j).natAbs)
        let e_tilde : Fin n → ℝ := fun i =>
          (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
        ∃ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v ∧
          (∀ j : Fin n, 0 < lam j) ∧
          Monotone lam ∧
          (∏ j : Fin n, lam j ≤ C0) ∧
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) ∧
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) ∧
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) ∧
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) ∧
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) := by
  exact SubspaceTheorem.s_adic_davenport_minima_reduction_proof n hn S hS L_inf hL_inf_alg hL_inf_det
    L_p hL_p_alg hL_p_det e_inf e_p η hη hsum
