-- Prove2me | solution 2 for DimFreeShadow.Supplement.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:30:30.345084+00:00
-- url     : https://prove2.me/submissions/72393ad4-679a-4641-8cf7-7a4a2fa1835b

import Mathlib
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_b9.hex_63.Def_DimFreeShadow_traceDistance
import Definitions.hex_76.hex_65.Def_DimFreeShadow_IsShadowStrategy
import Definitions.hex_dc.hex_6f.Def_DimFreeShadow_gridValue
import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open DimFreeShadow Matrix
open ShadowTomography.UpperBound (tensorPow)
open scoped MatrixOrder ComplexOrder

namespace DS53

variable {n : Type} [Fintype n] [DecidableEq n]

theorem traceNorm_eq (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| :=
  (CliffordCert.Optimal.Tools.hermitian_norm_facts X hX).1

theorem spectral (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl

theorem unitary_star_mul (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self _

theorem unitary_mul_star (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix n n ℂ) * star (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_mul_star_self _

/-- Helstrom bound: for a traceless Hermitian `X` and an effect `E`,
`|Tr(E X)| ≤ ½ ‖X‖₁`. -/
theorem effect_bound (X E : Matrix n n ℂ) (hX : X.IsHermitian) (hX0 : X.trace = 0)
    (hE : QAlgorithms.IsEffect E) :
    |(E * X).trace.re| ≤ (1 / 2) * WildeQIT.traceNorm X := by
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hX.eigenvalues with hlam
  set G : Matrix n n ℂ := star U * E * U with hG
  have hGpsd : G.PosSemidef := by
    have := hE.1.conjTranspose_mul_mul_same U
    simpa [hG, Matrix.star_eq_conjTranspose] using this
  have h1Gpsd : (1 - G).PosSemidef := by
    have := hE.2.conjTranspose_mul_mul_same U
    have e : Uᴴ * (1 - E) * U = 1 - G := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hG, ← Matrix.star_eq_conjTranspose,
        unitary_star_mul X hX]
    rw [e] at this
    exact this
  have htr : (E * X).trace = ∑ j, G j j * ((lam j : ℝ) : ℂ) := by
    rw [spectral X hX]
    rw [show E * (U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U) =
      (E * U * diagonal (fun i => ((lam i : ℝ) : ℂ))) * star U by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [show star U * E * U = G from rfl]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hg : ∀ j, 0 ≤ (G j j).re ∧ (G j j).re ≤ 1 ∧ (G j j).im = 0 := by
    intro j
    have h0 : 0 ≤ G j j := hGpsd.diag_nonneg
    have h1 : 0 ≤ (1 - G) j j := h1Gpsd.diag_nonneg
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h1
    have h0' := Complex.nonneg_iff.mp h0
    have h1' := Complex.nonneg_iff.mp h1
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h1'
    exact ⟨h0'.1, by linarith [h1'.1], h0'.2.symm⟩
  have hre : (E * X).trace.re = ∑ j, (G j j).re * lam j := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.mul_re, (hg j).2.2]
    simp
  have hsum0 : ∑ j, lam j = 0 := by
    have := hX.trace_eq_sum_eigenvalues
    rw [hX0] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at h2
    exact h2.symm
  rw [traceNorm_eq X hX, hre, abs_le]
  constructor
  · -- lower bound
    have : ∀ j, (lam j - |lam j|) / 2 ≤ (G j j).re * lam j := by
      intro j
      obtain ⟨g0, g1, _⟩ := hg j
      rcases le_or_gt 0 (lam j) with hl | hl
      · rw [abs_of_nonneg hl]; nlinarith
      · rw [abs_of_neg hl]; nlinarith
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => this j)
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum0] at hs
    linarith
  · have : ∀ j, (G j j).re * lam j ≤ (lam j + |lam j|) / 2 := by
      intro j
      obtain ⟨g0, g1, _⟩ := hg j
      rcases le_or_gt 0 (lam j) with hl | hl
      · rw [abs_of_nonneg hl]; nlinarith
      · rw [abs_of_neg hl]; nlinarith
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => this j)
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum0] at hs
    linarith


/-- Helstrom attainment: the positive spectral projector of a traceless Hermitian `X` is an
effect with `Tr(P X) = ½ ‖X‖₁`. -/
theorem effect_attains (X : Matrix n n ℂ) (hX : X.IsHermitian) (hX0 : X.trace = 0) :
    ∃ P : Matrix n n ℂ, QAlgorithms.IsEffect P ∧
      (P * X).trace.re = (1 / 2) * WildeQIT.traceNorm X := by
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hX.eigenvalues with hlam
  set c : n → ℂ := fun j => if 0 < lam j then 1 else 0 with hc
  refine ⟨U * diagonal c * star U, ⟨?_, ?_⟩, ?_⟩
  · have hd : (diagonal c).PosSemidef := PosSemidef.diagonal (fun j => by
      simp only [hc, Pi.zero_apply]; split_ifs <;> simp)
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have hd : (diagonal (fun j => 1 - c j)).PosSemidef := PosSemidef.diagonal (fun j => by
      simp only [hc, Pi.zero_apply]; split_ifs <;> simp)
    have e : 1 - U * diagonal c * star U = U * diagonal (fun j => 1 - c j) * star U := by
      have : diagonal (fun j => 1 - c j) = 1 - diagonal c := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Matrix.one_apply_ne h]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_mul_star X hX]
    rw [e]
    have := hd.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have htr : (U * diagonal c * star U * X).trace = ∑ j, c j * ((lam j : ℝ) : ℂ) := by
      conv_lhs => rw [spectral X hX]
      rw [show U * diagonal c * star U * (U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U) =
        U * (diagonal c * (star U * U) * diagonal (fun i => ((lam i : ℝ) : ℂ))) * star U by
          simp only [Matrix.mul_assoc]]
      rw [unitary_star_mul X hX, Matrix.mul_one, diagonal_mul_diagonal, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, unitary_star_mul X hX, Matrix.one_mul, trace_diagonal]
    rw [htr, Complex.re_sum, traceNorm_eq X hX]
    have hsum0 : ∑ j, lam j = 0 := by
      have := hX.trace_eq_sum_eigenvalues
      rw [hX0] at this
      have h2 := congrArg Complex.re this
      simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at h2
      exact h2.symm
    have hterm : ∀ j, (c j * ((lam j : ℝ) : ℂ)).re = (lam j + |lam j|) / 2 := by
      intro j
      simp only [hc]
      split_ifs with h
      · simp [abs_of_pos h]
      · push_neg at h
        simp [abs_of_nonpos h]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum0]
    ring


/-! ### Tensor products of single-system operators -/

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

/-- `A_0 ⊗ ⋯ ⊗ A_{T-1}` on `(ℂ^d)^{⊗T}`. -/
def tprod (A : Fin T → Matrix d d ℂ) : Matrix (Fin T → d) (Fin T → d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprod_mul (A B : Fin T → Matrix d d ℂ) :
    tprod A * tprod B = tprod (fun i => A i * B i) := by
  ext x z
  simp only [tprod, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tprod_conjTranspose (A : Fin T → Matrix d d ℂ) :
    (tprod A)ᴴ = tprod (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprod, conjTranspose_apply, star_prod]

theorem tprod_posSemidef (A : Fin T → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprod A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprod A = (tprod B)ᴴ * tprod B := by
    rw [tprod_conjTranspose, tprod_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprod (A : Fin T → Matrix d d ℂ) : (tprod A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprod]
  exact (Fintype.prod_sum (fun i (a : d) => A i a a)).symm

theorem tensorPow_eq_tprod (ρ : Matrix d d ℂ) : tensorPow ρ T = tprod (fun _ => ρ) := rfl

theorem trace_mul_posSemidef_nonneg {m : Type} [Fintype m] [DecidableEq m]
    (M P : Matrix m m ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

/-- Two matrices with the same traces against every matrix are equal. -/
theorem ext_of_trace_mul {m : Type} [Fintype m] [DecidableEq m] (N N' : Matrix m m ℂ)
    (h : ∀ X : Matrix m m ℂ, (N * X).trace = (N' * X).trace) : N = N' := by
  ext a b
  have := h (Matrix.single b a 1)
  have e : ∀ K : Matrix m m ℂ, (K * Matrix.single b a 1).trace = K a b := by
    intro K
    rw [Matrix.trace]
    simp only [diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [e, e] at this
  exact this

/-- The partial expectation of `M` against all factors but the `j`-th. -/
noncomputable def pexp (M : Matrix (Fin T → d) (Fin T → d) ℂ) (A : Fin T → Matrix d d ℂ)
    (j : Fin T) : Matrix d d ℂ :=
  fun a b => ∑ x : Fin T → d, ∑ y : Fin T → d,
    if x j = a ∧ y j = b then M x y * ∏ i ∈ Finset.univ.erase j, A i (y i) (x i) else 0

theorem tprod_update_apply (A : Fin T → Matrix d d ℂ) (j : Fin T) (X : Matrix d d ℂ)
    (x y : Fin T → d) :
    tprod (Function.update A j X) x y = X (x j) (y j) * ∏ i ∈ Finset.univ.erase j, A i (x i) (y i) := by
  simp only [tprod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem trace_pexp (M : Matrix (Fin T → d) (Fin T → d) ℂ) (A : Fin T → Matrix d d ℂ)
    (j : Fin T) (X : Matrix d d ℂ) :
    (M * tprod (Function.update A j X)).trace = (pexp M A j * X).trace := by
  set R : (Fin T → d) → (Fin T → d) → ℂ :=
    fun y x => ∏ i ∈ Finset.univ.erase j, A i (y i) (x i) with hR
  have lhs : (M * tprod (Function.update A j X)).trace =
      ∑ x : Fin T → d, ∑ y : Fin T → d, M x y * R y x * X (y j) (x j) := by
    simp only [Matrix.trace, diag_apply, mul_apply, tprod_update_apply, hR]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  have rhs : (pexp M A j * X).trace =
      ∑ a : d, ∑ b : d, ∑ x : Fin T → d, ∑ y : Fin T → d,
        (if x j = a ∧ y j = b then M x y * R y x * X b a else 0) := by
    simp only [Matrix.trace, diag_apply, mul_apply, pexp, hR]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  rw [lhs, rhs]
  have inner : ∀ x y : Fin T → d, M x y * R y x * X (y j) (x j) =
      ∑ a : d, ∑ b : d, (if x j = a ∧ y j = b then M x y * R y x * X b a else 0) := by
    intro x y
    rw [Finset.sum_eq_single (x j)]
    · rw [Finset.sum_eq_single (y j)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero (fun b _ => ?_)
      simp [Ne.symm ha]
    · simp
  simp_rw [inner]
  -- reorder the four sums
  set G : (Fin T → d) → (Fin T → d) → d → d → ℂ :=
    fun x y a b => if x j = a ∧ y j = b then M x y * R y x * X b a else 0 with hG
  show ∑ x, ∑ y, ∑ a, ∑ b, G x y a b = ∑ a, ∑ b, ∑ x, ∑ y, G x y a b
  calc ∑ x, ∑ y, ∑ a, ∑ b, G x y a b = ∑ x, ∑ a, ∑ y, ∑ b, G x y a b :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ a, ∑ x, ∑ y, ∑ b, G x y a b := Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ y, G x y a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
    _ = ∑ a, ∑ b, ∑ x, ∑ y, G x y a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)


theorem pexp_sub (M₁ M₂ : Matrix (Fin T → d) (Fin T → d) ℂ) (A : Fin T → Matrix d d ℂ)
    (j : Fin T) : pexp (M₁ - M₂) A j = pexp M₁ A j - pexp M₂ A j := by
  apply ext_of_trace_mul
  intro X
  rw [← trace_pexp, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
    trace_pexp, trace_pexp]

theorem pexp_one (A : Fin T → Matrix d d ℂ) (j : Fin T)
    (hA : ∀ i, i ≠ j → (A i).trace = 1) : pexp 1 A j = 1 := by
  apply ext_of_trace_mul
  intro X
  rw [← trace_pexp, Matrix.one_mul, Matrix.one_mul, trace_tprod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [Finset.prod_eq_one (fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact hA i (Finset.ne_of_mem_erase hi)), mul_one]

theorem pexp_isHermitian (M : Matrix (Fin T → d) (Fin T → d) ℂ) (hM : M.IsHermitian)
    (A : Fin T → Matrix d d ℂ) (j : Fin T) (hA : ∀ i, (A i).IsHermitian) :
    (pexp M A j).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, pexp]
  rw [star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [star_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with h1 h2 h2
  · rw [star_mul, star_prod]
    have e1 : star (M x y) = M y x := by
      have := congrFun (congrFun hM y) x
      rw [conjTranspose_apply] at this
      exact this
    rw [e1, mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have := congrFun (congrFun (hA i) (x i)) (y i)
    rw [conjTranspose_apply] at this
    exact this
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

theorem pexp_posSemidef (M : Matrix (Fin T → d) (Fin T → d) ℂ) (hM : M.PosSemidef)
    (A : Fin T → Matrix d d ℂ) (j : Fin T) (hA : ∀ i, (A i).PosSemidef) :
    (pexp M A j).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨pexp_isHermitian M hM.1 A j (fun i => (hA i).1), fun v => ?_⟩
  have hq : star v ⬝ᵥ (pexp M A j *ᵥ v) = (pexp M A j * vecMulVec v (star v)).trace := by
    simp only [Matrix.trace, diag_apply, mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  rw [hq, ← trace_pexp]
  apply trace_mul_posSemidef_nonneg M _ hM
  apply tprod_posSemidef
  intro i
  by_cases hi : i = j
  · subst hi; rw [Function.update_self]; exact posSemidef_vecMulVec_self_star v
  · rw [Function.update_of_ne hi]; exact hA i

theorem pexp_isEffect (M : Matrix (Fin T → d) (Fin T → d) ℂ) (hM : QAlgorithms.IsEffect M)
    (A : Fin T → Matrix d d ℂ) (j : Fin T) (hA : ∀ i, (A i).PosSemidef)
    (hA1 : ∀ i, i ≠ j → (A i).trace = 1) :
    QAlgorithms.IsEffect (pexp M A j) := by
  refine ⟨pexp_posSemidef M hM.1 A j hA, ?_⟩
  rw [← pexp_one A j hA1, ← pexp_sub]
  exact pexp_posSemidef _ hM.2 A j hA


theorem posSemidef_finset_sum' {m : Type} [Fintype m] {ι : Type} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- One step of the hybrid argument. -/
theorem hybrid_step (ρ σ : Matrix d d ℂ) (m : ℕ) (hm : m < T) :
    tprod (fun i : Fin T => if (i : ℕ) < m + 1 then ρ else σ) -
      tprod (fun i : Fin T => if (i : ℕ) < m then ρ else σ) =
    tprod (Function.update (fun i : Fin T => if (i : ℕ) < m then ρ else σ) ⟨m, hm⟩ (ρ - σ)) := by
  ext x y
  rw [Matrix.sub_apply, tprod_update_apply]
  simp only [tprod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨m, hm⟩ : Fin T)),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin T => (if (i : ℕ) < m then ρ else σ) (x i) (y i))
      (Finset.mem_univ (⟨m, hm⟩ : Fin T))]
  have hrest : ∏ i ∈ Finset.univ.erase (⟨m, hm⟩ : Fin T),
      (if (i : ℕ) < m + 1 then ρ else σ) (x i) (y i) =
      ∏ i ∈ Finset.univ.erase (⟨m, hm⟩ : Fin T), (if (i : ℕ) < m then ρ else σ) (x i) (y i) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hne : (i : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
    have : ((i : ℕ) < m + 1) ↔ ((i : ℕ) < m) := by omega
    simp only [this]
  rw [hrest]
  simp only [lt_add_one, if_true, lt_irrefl, if_false, Matrix.sub_apply]
  ring

/-- The hybrid bound: for every effect `M` on `T` copies,
`|Tr(M(ρ^{⊗T} − σ^{⊗T}))| ≤ T · ½‖ρ − σ‖₁`. -/
theorem tensor_effect_bound (ρ σ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hσ : WildeQIT.IsDensityOperator σ) (M : Matrix (Fin T → d) (Fin T → d) ℂ)
    (hM : QAlgorithms.IsEffect M) :
    |(M * (tensorPow ρ T - tensorPow σ T)).trace.re| ≤
      T * ((1 / 2) * WildeQIT.traceNorm (ρ - σ)) := by
  set Z : ℕ → Matrix (Fin T → d) (Fin T → d) ℂ :=
    fun m => tprod (fun i : Fin T => if (i : ℕ) < m then ρ else σ) with hZ
  have hZT : Z T = tensorPow ρ T := by
    rw [hZ, tensorPow_eq_tprod]
    simp only
    rw [show (fun i : Fin T => if (i : ℕ) < T then ρ else σ) = fun _ => ρ from
      funext (fun i => by simp [i.isLt])]
  have hZ0 : Z 0 = tensorPow σ T := by
    rw [hZ, tensorPow_eq_tprod]
    simp only
    rw [show (fun i : Fin T => if (i : ℕ) < 0 then ρ else σ) = fun _ => σ from
      funext (fun i => by simp)]
  have htel : tensorPow ρ T - tensorPow σ T = ∑ m ∈ Finset.range T, (Z (m + 1) - Z m) := by
    rw [Finset.sum_range_sub, hZT, hZ0]
  have hX : (ρ - σ).IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  have hX0 : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρ.2, hσ.2, sub_self]
  have hterm : ∀ m ∈ Finset.range T, |(M * (Z (m + 1) - Z m)).trace.re| ≤
      (1 / 2) * WildeQIT.traceNorm (ρ - σ) := by
    intro m hm
    have hm' : m < T := Finset.mem_range.mp hm
    rw [hZ]
    simp only
    rw [hybrid_step ρ σ m hm', trace_pexp]
    apply effect_bound (ρ - σ) _ hX hX0
    apply pexp_isEffect M hM
    · intro i; split_ifs; exacts [hρ.1, hσ.1]
    · intro i _; split_ifs; exacts [hρ.2, hσ.2]
  rw [htel, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  calc |∑ m ∈ Finset.range T, (M * (Z (m + 1) - Z m)).trace.re|
      ≤ ∑ m ∈ Finset.range T, |(M * (Z (m + 1) - Z m)).trace.re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range T, (1 / 2) * WildeQIT.traceNorm (ρ - σ) := Finset.sum_le_sum hterm
    _ = T * ((1 / 2) * WildeQIT.traceNorm (ρ - σ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]


/-- Event bound of Lemma 5.3, item 3. -/
theorem event_bound (ρ σ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hσ : WildeQIT.IsDensityOperator σ) {Z : Type} [Fintype Z]
    (Nz : Z → Matrix (Fin T → d) (Fin T → d) ℂ) (hN : QAlgorithms.IsPOVM Nz) (Aev : Finset Z) :
    |∑ z ∈ Aev, (Nz z * tensorPow ρ T).trace.re - ∑ z ∈ Aev, (Nz z * tensorPow σ T).trace.re|
      ≤ T * traceDistance ρ σ := by
  classical
  set Mev := ∑ z ∈ Aev, Nz z with hMev
  have hMeff : QAlgorithms.IsEffect Mev := by
    refine ⟨posSemidef_finset_sum' _ _ (fun z _ => hN.1 z), ?_⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ Aev) Nz
    rw [hN.2] at hsplit
    have : 1 - Mev = ∑ z ∈ Finset.univ.filter (fun z => z ∉ Aev), Nz z := by
      rw [← hsplit, hMev, Finset.filter_mem_eq_inter, Finset.univ_inter, add_sub_cancel_left]
    rw [this]
    exact posSemidef_finset_sum' _ _ (fun z _ => hN.1 z)
  have hlin : ∑ z ∈ Aev, (Nz z * tensorPow ρ T).trace.re -
      ∑ z ∈ Aev, (Nz z * tensorPow σ T).trace.re =
      (Mev * (tensorPow ρ T - tensorPow σ T)).trace.re := by
    rw [hMev, Matrix.mul_sub, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sub,
      Matrix.trace_sum, Matrix.trace_sum, Complex.sub_re, Complex.re_sum, Complex.re_sum]
  rw [hlin]
  exact tensor_effect_bound ρ σ hρ hσ Mev hMeff

theorem expectation_bound (ρ σ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hσ : WildeQIT.IsDensityOperator σ) (E : Matrix d d ℂ) (hE : QAlgorithms.IsEffect E) :
    |(E * ρ).trace.re - (E * σ).trace.re| ≤ traceDistance ρ σ := by
  have hX : (ρ - σ).IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  have hX0 : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρ.2, hσ.2, sub_self]
  have := effect_bound (ρ - σ) E hX hX0 hE
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at this
  exact this

theorem prob_nonneg (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (N : Matrix (Fin T → d) (Fin T → d) ℂ) (hN : N.PosSemidef) :
    0 ≤ (N * tensorPow ρ T).trace.re := by
  have h := trace_mul_posSemidef_nonneg N (tensorPow ρ T) hN (tprod_posSemidef _ (fun _ => hρ.1))
  exact (Complex.nonneg_iff.mp h).1

end DS53

open DS53 in
theorem solution {d : Type} [Fintype d] [DecidableEq d] {M : ℕ} (E : Fin M → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) (ϵ ε β δ : ℝ) (hϵ : 0 < ϵ) (hϵε : ϵ < ε)
    (hε1 : ε ≤ 1) (hβ : 0 < β) (hβδ : β < δ) (hδ1 : δ < 1) (T : ℕ) (hT : 1 ≤ T) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ ε - ϵ) (hs2 : s ≤ (δ - β) / T)
    (Fs : Finset (Matrix d d ℂ)) (hFs : ∀ σ ∈ Fs, WildeQIT.IsDensityOperator σ)
    (hnet : ∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ →
      ∃ σ ∈ Fs, traceDistance ρ σ ≤ s)
    (N : Grid M ϵ → Matrix (Fin T → d) (Fin T → d) ℂ) (hN : QAlgorithms.IsPOVM N)
    (hNβ : ∀ σ ∈ Fs, failureProb E N gridValue ϵ σ ≤ β) :
    ∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ →
      failureProb E N gridValue ε ρ ≤ δ := by
  classical
  intro ρ hρ
  obtain ⟨σ, hσF, hρσ⟩ := hnet ρ hρ
  have hσ := hFs σ hσF
  have hβσ := hNβ σ hσF
  unfold failureProb at hβσ ⊢
  set A := Finset.univ.filter
    (fun z : Grid M ϵ => ∃ j, ε < |gridValue z j - (Matrix.trace (E j * ρ)).re|) with hA
  set B := Finset.univ.filter
    (fun z : Grid M ϵ => ∃ j, ϵ < |gridValue z j - (Matrix.trace (E j * σ)).re|) with hB
  have hAB : A ⊆ B := by
    intro z hz
    rw [hA, Finset.mem_filter] at hz
    rw [hB, Finset.mem_filter]
    obtain ⟨j, hj⟩ := hz.2
    refine ⟨Finset.mem_univ _, j, ?_⟩
    have h1 := expectation_bound ρ σ hρ hσ (E j) (hE j)
    have h2 : |gridValue z j - (E j * ρ).trace.re| ≤
        |gridValue z j - (E j * σ).trace.re| + |(E j * ρ).trace.re - (E j * σ).trace.re| := by
      have := abs_sub_le (gridValue z j) ((E j * σ).trace.re) ((E j * ρ).trace.re)
      rw [abs_sub_comm ((E j * σ).trace.re) ((E j * ρ).trace.re)] at this
      exact this
    linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hstep1 : ∑ z ∈ A, (N z * tensorPow ρ T).trace.re ≤
      ∑ z ∈ B, (N z * tensorPow ρ T).trace.re :=
    Finset.sum_le_sum_of_subset_of_nonneg hAB (fun z _ _ => prob_nonneg ρ hρ (N z) (hN.1 z))
  have hstep2 := event_bound ρ σ hρ hσ N hN B
  have hTs : (T : ℝ) * traceDistance ρ σ ≤ δ - β := by
    calc (T : ℝ) * traceDistance ρ σ ≤ T * s := mul_le_mul_of_nonneg_left hρσ hTpos.le
      _ ≤ T * ((δ - β) / T) := mul_le_mul_of_nonneg_left hs2 hTpos.le
      _ = δ - β := by field_simp
  have habs := (abs_le.mp hstep2).2
  have hgoal : ∑ z ∈ A, (N z * tensorPow ρ T).trace.re ≤ δ := by linarith
  convert hgoal using 1
