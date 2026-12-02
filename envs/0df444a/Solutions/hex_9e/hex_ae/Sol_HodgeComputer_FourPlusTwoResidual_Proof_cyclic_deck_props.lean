-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:58:40.367115+00:00
-- url     : https://prove2.me/submissions/e689d28c-45d6-4f72-a45f-7c8b282f9ad5

import Definitions.hex_51.hex_a3.Def_HodgeComputerFPT_Cyclic_Algebra
import Theorems.hex_e7.hex_2b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_algebra_props

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section DeckProofs

variable {K : Type u} [Field K] [CharZero K]

private lemma CubicExt.uElem_cube_add_h {A : Type u} [CommRing A] {h : A} :
    (CubicExt.uElem (h := h)) ^ 3 + algebraMap A (CubicExt h) h = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.uElem_cube_add_h

omit [CharZero K] in
private lemma CubicExt.deckAut_comp_deckAut_comp_deckAut {A : Type u} [CommRing A] [Algebra K A] {h : A}
    (ζ : K) (hζ : ζ ^ 3 = 1) :
    ((CubicExt.deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
      ((CubicExt.deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
        (CubicExt.deckAut (K := K) (h := h) ζ hζ).toAlgHom)) = AlgHom.id K (CubicExt h) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.deckAut_comp_deckAut_comp_deckAut ζ hζ

omit [CharZero K] in
private lemma interiorContraction_mul {A : Type u} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    interiorContraction φ (x * y) =
      interiorContraction φ x * y + deRhamParity K A x * interiorContraction φ y :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.interiorContraction_mul φ x y

omit [CharZero K] in
private lemma projKer_add_wedge_contraction {A : Type u} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A) (x : DeRhamAlg K A) :
    projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x = x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.projKer_add_wedge_contraction φ ω₀ x

omit [CharZero K] in
private lemma interiorContraction_projKer {A : Type u} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A)
    (h1 : φ ω₀ = 1) (x : DeRhamAlg K A) :
    interiorContraction φ (projKer φ ω₀ x) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.interiorContraction_projKer φ ω₀ h1 x

lemma zeta_ne_one {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 1 := by
  intro h; subst h
  have h3 : (3 : K) = 0 := by linear_combination hζ
  norm_num at h3

lemma one_sub_three_mul_ne_zero (m : ℕ) : (1 - 3 * (m : K)) ≠ 0 := by
  intro h
  have hZ : ((1 - 3 * (m : ℤ) : ℤ) : K) = 0 := by push_cast; exact h
  have h0 : (1 - 3 * (m : ℤ) : ℤ) = 0 := Int.cast_eq_zero.mp hZ
  omega

/-- Generic induction principle on `⋀[R]^p M` for any finite `Module.Basis ι R M`:
a submodule containing all basis wedges `ιMulti R p (b ∘ idx)` contains all of `⋀[R]^p M`. -/
lemma exteriorPower_basis_induction {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : R) x, P x → P (c • x))
    (hbasis : ∀ idx : Fin p → ι, P (ExteriorAlgebra.ιMulti R p (b ∘ idx)))
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) : P x := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R p] at hx
  refine Submodule.span_induction ?_ h0 (fun u v _ _ hu hv => hadd u v hu hv)
    (fun c u _ hu => hsmul c u hu) hx
  rintro _ ⟨v, rfl⟩
  -- Induct on the number `k` of remaining non-basis slots (`0, …, k - 1`)!
  suffices hstep : ∀ (k : ℕ) (hk : k ≤ p) (w : Fin p → M),
      (∀ j : Fin p, k ≤ j.1 → ∃ i : ι, w j = b i) → P (ExteriorAlgebra.ιMulti R p w) by
    exact hstep p le_rfl v (fun j hj => absurd hj (not_le_of_gt j.2))
  intro k
  induction k with
  | zero =>
    intro _ w hw
    have hidx : ∃ idx : Fin p → ι, w = b ∘ idx := by
      refine ⟨fun j => (hw j (Nat.zero_le _)).choose, ?_⟩
      funext j; exact (hw j (Nat.zero_le _)).choose_spec
    obtain ⟨idx, rfl⟩ := hidx
    exact hbasis idx
  | succ k ih =>
    intro hk w hw
    let j0 : Fin p := ⟨k, hk⟩
    have hsum : w j0 = ∑ i : ι, b.repr (w j0) i • b i := (b.sum_repr (w j0)).symm
    have hw_eq : w = Function.update w j0 (∑ i : ι, b.repr (w j0) i • b i) := by
      funext j; by_cases hj : j = j0
      · subst hj; rw [Function.update_self]; exact hsum
      · rw [Function.update_of_ne hj]
    rw [hw_eq, AlternatingMap.map_update_sum]
    have hPsum : ∀ (s : Finset ι) (f : ι → ExteriorAlgebra R M),
        (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha]
        exact hadd _ _ (hf a (Finset.mem_insert_self _ _))
          (ihs fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hPsum Finset.univ _ fun i _ => ?_
    rw [AlternatingMap.map_update_smul]
    refine hsmul _ _ (ih (Nat.le_of_succ_le hk) (Function.update w j0 (b i)) ?_)
    intro j hj
    by_cases hjk : j.1 = k
    · have hj0 : j = j0 := Fin.ext hjk
      subst hj0; exact ⟨i, by simp⟩
    · have hjgt : k + 1 ≤ j.1 := by omega
      have hjne : j ≠ j0 := fun h => hjk (congrArg Fin.val h)
      simpa [hjne] using hw j hjgt

/-- Additive-group version of `exteriorPower_basis_induction`: any additive predicate `P` holding
on all scalar-multiples `c • ιMulti R p (b ∘ idx)` holds on all of `⋀[R]^p M`. -/
lemma exteriorPower_basis_add_induction {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (c : R) (idx : Fin p → ι), P (c • ExteriorAlgebra.ιMulti R p (b ∘ idx)))
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) : P x := by
  have hQ : ∀ c : R, P (c • x) :=
    exteriorPower_basis_induction b p (fun y => ∀ c : R, P (c • y))
      (fun c => by rw [smul_zero]; exact h0)
      (fun y₁ y₂ hy₁ hy₂ c => by rw [smul_add]; exact hadd _ _ (hy₁ c) (hy₂ c))
      (fun d y hy c => by rw [smul_smul]; exact hy (c * d))
      (fun idx c => hgen c idx) hx
  simpa [one_smul] using hQ 1

variable {A : Type u} [CommRing A] [Algebra K A] {h : A}

variable {A : Type u} [CommRing A] [Algebra K A] {h : A}

omit [CharZero K] in
/-- In `Ω¹_{CubicExt h / K}`, `d(h) = -3 u² du`. -/
lemma D_ofBase_h :
    KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) =
      -((3 : CubicExt h) * CubicExt.uElem ^ 2) •
        KaehlerDifferential.D K (CubicExt h) CubicExt.uElem := by
  have h0 : KaehlerDifferential.D K (CubicExt h) (CubicExt.uElem ^ 3 + CubicExt.ofBase (K := K) (h := h) h) = 0 := by
    rw [show CubicExt.uElem ^ 3 + CubicExt.ofBase (K := K) (h := h) h = 0 from CubicExt.uElem_cube_add_h,
        map_zero]
  rw [map_add, Derivation.leibniz_pow] at h0
  simp only [show (3 : ℕ) - 1 = 2 by rfl] at h0
  rw [← Nat.cast_smul_eq_nsmul (CubicExt h) 3, Nat.cast_ofNat, smul_smul] at h0
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h0

omit [CharZero K] in
lemma deckDeRhamAlg_cube (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg (h := h) ζ hζ (deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)) = x := by
  have h3 := CubicExt.deckAut_comp_deckAut_comp_deckAut (K := K) (h := h) ζ (zeta_cube hζ)
  have hcomp : (deckDeRhamAlg (h := h) ζ hζ).comp
      ((deckDeRhamAlg (h := h) ζ hζ).comp (deckDeRhamAlg (h := h) ζ hζ)) = AlgHom.id K _ := by
    simp only [deckDeRhamAlg, ← deRhamAlgMap_comp, h3, deRhamAlgMap_id]
  exact AlgHom.congr_fun hcomp x

omit [CharZero K] in
lemma deckDeRhamChain_cube (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (deckDeRhamChain (h := h) ζ hζ).comp
        ((deckDeRhamChain (h := h) ζ hζ).comp (deckDeRhamChain (h := h) ζ hζ)) =
      KChainMap.id (deRhamComplex K (CubicExt h)) := by
  rw [deckDeRhamChain, ← deRhamComplexMap_comp, ← deRhamComplexMap_comp,
      CubicExt.deckAut_comp_deckAut_comp_deckAut, deRhamComplexMap_id]

omit [CharZero K] in
lemma deckDeRhamAlg_parity (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (deRhamParity K (CubicExt h) x) =
      deRhamParity K (CubicExt h) (deckDeRhamAlg ζ hζ x) :=
  deRhamAlgMap_parity (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom x

omit [CharZero K] in
lemma deckDeRhamAlg_du (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    deckDeRhamAlg (h := h) ζ hζ
        (ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) =
      ζ • ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) := by
  rw [deckDeRhamAlg, deRhamAlgMap_ι, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_uElem,
      Derivation.map_smul, ← algebraMap_smul (CubicExt h) ζ, map_smul, algebraMap_smul]

omit [CharZero K] in
lemma deckDeRhamAlg_D_ofBase (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (a : A) :
    deckDeRhamAlg (h := h) ζ hζ
        (ExteriorAlgebra.ι (CubicExt h)
          (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a))) =
      ExteriorAlgebra.ι (CubicExt h)
        (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a)) := by
  rw [deckDeRhamAlg, deRhamAlgMap_ι, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_ofBase]

omit [CharZero K] in
lemma deckProjAlg_smul_ofBase (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (μ : K) (a : A)
    (z : DeRhamAlg K (CubicExt h)) :
    deckProjAlg ζ hζ μ (CubicExt.ofBase (K := K) (h := h) a • z) =
      CubicExt.ofBase (K := K) (h := h) a • deckProjAlg ζ hζ μ z := by
  dsimp only [deckProjAlg, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [deckDeRhamAlg_smul, CubicExt.deckAut_ofBase]
  rw [smul_comm (μ ^ 2) (CubicExt.ofBase (K := K) (h := h) a),
      smul_comm μ (CubicExt.ofBase (K := K) (h := h) a),
      ← smul_add, ← smul_add, smul_comm (3 : K)⁻¹ (CubicExt.ofBase (K := K) (h := h) a)]

lemma deckProjAlg_of_eq (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K} (hμ3 : μ ^ 3 = 1)
    {x : DeRhamAlg K (CubicExt h)} (hx : deckDeRhamAlg ζ hζ x = μ • x) :
    deckProjAlg ζ hζ μ x = x := by
  have hx2 : deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x) = μ ^ 2 • x := by
    rw [hx, map_smul, hx, smul_smul, sq]
  change (3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
    μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)) = x
  rw [hx2, hx, smul_smul, smul_smul, show μ ^ 2 * μ = μ ^ 3 by ring,
      show μ * μ ^ 2 = μ ^ 3 by ring, hμ3, one_smul]
  rw [← one_smul K x, ← add_smul, ← add_smul, smul_smul]
  have h3 : (3 : K) ≠ 0 := by norm_num
  rw [show (3 : K)⁻¹ * (1 + 1 + 1) = 1 by field_simp [h3]; ring, one_smul]

omit [CharZero K] in
lemma deckProjAlg_eigen (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K} (hμ3 : μ ^ 3 = 1)
    (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (deckProjAlg ζ hζ μ x) = μ • deckProjAlg ζ hζ μ x := by
  change deckDeRhamAlg ζ hζ ((3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
    μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x))) =
    μ • ((3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
      μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)))
  simp only [map_smul, map_add, deckDeRhamAlg_cube, smul_add, smul_smul]
  rw [show μ * (3 : K)⁻¹ = (3 : K)⁻¹ * μ by ring,
      show μ * ((3 : K)⁻¹ * μ ^ 2) = (3 : K)⁻¹ by
        have : μ * ((3 : K)⁻¹ * μ ^ 2) = (3 : K)⁻¹ * μ ^ 3 := by ring
        rw [this, hμ3, mul_one],
      show μ * ((3 : K)⁻¹ * μ) = (3 : K)⁻¹ * μ ^ 2 by ring]
  abel

/-- On `b : CubicExt h`, the `ζ`-projector extracts `⟨0, b.p1, 0⟩`. -/
lemma deckProj_coeff_zeta (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, b.p1, 0⟩ := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hζ3 := zeta_cube hζ
  apply CubicExt.ext
  · simp only [CubicExt.smulK_p0, CubicExt.add_p0, CubicExt.deckAut_p0]
    rw [show b.p0 + ζ ^ 2 • b.p0 + ζ • b.p0 = (1 + ζ ^ 2 + ζ : K) • b.p0 by
          simp only [add_smul, one_smul],
        show (1 + ζ ^ 2 + ζ : K) = 0 by linear_combination hζ, zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p1, CubicExt.add_p1, CubicExt.deckAut_p1, smul_smul]
    rw [show b.p1 + (ζ ^ 2 * ζ) • b.p1 + (ζ * (ζ * ζ)) • b.p1 =
          (1 + ζ ^ 2 * ζ + ζ * (ζ * ζ) : K) • b.p1 by simp only [add_smul, one_smul],
        smul_smul, show (3 : K)⁻¹ * (1 + ζ ^ 2 * ζ + ζ * (ζ * ζ)) = 1 by
          have : 1 + ζ ^ 2 * ζ + ζ * (ζ * ζ) = 1 + ζ ^ 3 + ζ ^ 3 := by ring
          rw [this, hζ3]; field_simp [h3]; ring,
        one_smul]
  · simp only [CubicExt.smulK_p2, CubicExt.add_p2, CubicExt.deckAut_p2, smul_smul]
    rw [show b.p2 + (ζ ^ 2 * ζ ^ 2) • b.p2 + (ζ * (ζ ^ 2 * ζ ^ 2)) • b.p2 =
          (1 + ζ ^ 2 * ζ ^ 2 + ζ * (ζ ^ 2 * ζ ^ 2) : K) • b.p2 by simp only [add_smul, one_smul],
        show (1 + ζ ^ 2 * ζ ^ 2 + ζ * (ζ ^ 2 * ζ ^ 2) : K) = 0 by
          have : 1 + ζ ^ 2 * ζ ^ 2 + ζ * (ζ ^ 2 * ζ ^ 2) =
            1 + ζ ^ 3 * ζ + ζ ^ 3 * ζ ^ 2 := by ring
          rw [this, hζ3]; linear_combination hζ,
        zero_smul, smul_zero]

/-- On `b : CubicExt h`, the `1`-projector extracts `⟨b.p0, 0, 0⟩`. -/
lemma deckProj_coeff_one (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨b.p0, 0, 0⟩ := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hζ3 := zeta_cube hζ
  apply CubicExt.ext
  · simp only [CubicExt.smulK_p0, CubicExt.add_p0, CubicExt.deckAut_p0]
    rw [show b.p0 + b.p0 + b.p0 = (1 + 1 + 1 : K) • b.p0 by simp only [add_smul, one_smul],
        smul_smul, show (3 : K)⁻¹ * (1 + 1 + 1) = 1 by field_simp [h3]; ring, one_smul]
  · simp only [CubicExt.smulK_p1, CubicExt.add_p1, CubicExt.deckAut_p1, smul_smul]
    rw [show b.p1 + ζ • b.p1 + (ζ * ζ) • b.p1 = (1 + ζ + ζ * ζ : K) • b.p1 by
          simp only [add_smul, one_smul],
        show (1 + ζ + ζ * ζ : K) = 0 by linear_combination hζ, zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p2, CubicExt.add_p2, CubicExt.deckAut_p2, smul_smul]
    rw [show b.p2 + ζ ^ 2 • b.p2 + (ζ ^ 2 * ζ ^ 2) • b.p2 =
          (1 + ζ ^ 2 + ζ ^ 2 * ζ ^ 2 : K) • b.p2 by simp only [add_smul, one_smul],
        show (1 + ζ ^ 2 + ζ ^ 2 * ζ ^ 2 : K) = 0 by
          have : 1 + ζ ^ 2 + ζ ^ 2 * ζ ^ 2 = 1 + ζ ^ 2 + ζ ^ 3 * ζ := by ring
          rw [this, hζ3]; linear_combination hζ,
        zero_smul, smul_zero]

/-- On `b : CubicExt h`, the `ζ²`-projector extracts `⟨0, 0, b.p2⟩`. -/
lemma deckProj_coeff_zetaSq (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, 0, b.p2⟩ := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hζ3 := zeta_cube hζ
  apply CubicExt.ext
  · simp only [CubicExt.smulK_p0, CubicExt.add_p0, CubicExt.deckAut_p0]
    rw [show b.p0 + ζ • b.p0 + ζ ^ 2 • b.p0 = (1 + ζ + ζ ^ 2 : K) • b.p0 by
          simp only [add_smul, one_smul],
        show (1 + ζ + ζ ^ 2 : K) = 0 by linear_combination hζ, zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p1, CubicExt.add_p1, CubicExt.deckAut_p1, smul_smul]
    rw [show b.p1 + (ζ * ζ) • b.p1 + (ζ ^ 2 * (ζ * ζ)) • b.p1 =
          (1 + ζ * ζ + ζ ^ 2 * (ζ * ζ) : K) • b.p1 by simp only [add_smul, one_smul],
        show (1 + ζ * ζ + ζ ^ 2 * (ζ * ζ) : K) = 0 by
          have : 1 + ζ * ζ + ζ ^ 2 * (ζ * ζ) = 1 + ζ ^ 2 + ζ ^ 3 * ζ := by ring
          rw [this, hζ3]; linear_combination hζ,
        zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p2, CubicExt.add_p2, CubicExt.deckAut_p2, smul_smul]
    rw [show b.p2 + (ζ * ζ ^ 2) • b.p2 + (ζ ^ 2 * (ζ ^ 2 * ζ ^ 2)) • b.p2 =
          (1 + ζ * ζ ^ 2 + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2) : K) • b.p2 by simp only [add_smul, one_smul],
        smul_smul, show (3 : K)⁻¹ * (1 + ζ * ζ ^ 2 + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2)) = 1 by
          have : 1 + ζ * ζ ^ 2 + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2) = 1 + ζ ^ 3 + (ζ ^ 3) ^ 2 := by ring
          rw [this, hζ3]; field_simp [h3]; ring,
        one_smul]

lemma deckProjAlg_smul_of_fix (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (b : CubicExt h) {w : DeRhamAlg K (CubicExt h)} (hw : deckDeRhamAlg ζ hζ w = w) :
    deckProjAlg ζ hζ ζ (b • w) = (⟨0, b.p1, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w := by
  constructor
  · change (3 : K)⁻¹ • (b • w + ζ ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw]
    rw [← smul_assoc, ← smul_assoc, ← add_smul, ← add_smul, ← smul_assoc,
        deckProj_coeff_zeta ζ hζ b]
  · change (3 : K)⁻¹ • (b • w + (1 : K) ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      (1 : K) • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw, one_pow, one_smul]
    rw [← add_smul, ← add_smul, ← smul_assoc, deckProj_coeff_one ζ hζ b]

lemma deckProjAlg_smul_of_zeta (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (b : CubicExt h) {w : DeRhamAlg K (CubicExt h)} (hw : deckDeRhamAlg ζ hζ w = ζ • w) :
    deckProjAlg ζ hζ ζ (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨0, 0, b.p2⟩ : CubicExt h) • w := by
  have hζ3 := zeta_cube hζ
  constructor
  · change (3 : K)⁻¹ • (b • w + ζ ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw, map_smul, smul_comm (CubicExt.deckAut _ _ _)]
    rw [smul_smul, show ζ ^ 2 * ζ = 1 by rw [← pow_succ, hζ3], one_smul]
    rw [smul_smul, smul_smul, show ζ * ζ * ζ = 1 by rw [← pow_two, ← pow_succ, hζ3], one_smul]
    rw [← add_smul, ← add_smul, ← smul_assoc, deckProj_coeff_one ζ hζ b]
  · change (3 : K)⁻¹ • (b • w + (1 : K) ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      (1 : K) • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw, map_smul, one_pow, one_smul,
      smul_comm (CubicExt.deckAut _ _ _)]
    rw [smul_smul, ← sq, ← smul_assoc, ← smul_assoc, ← add_smul, ← add_smul, ← smul_assoc,
        deckProj_coeff_zetaSq ζ hζ b]

omit [CharZero K] in
lemma deRhamAlgMap_ιMulti {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (p : ℕ) (v : Fin p → KaehlerDifferential K R) :
    deRhamAlgMap f (ExteriorAlgebra.ιMulti R p v) =
      ExteriorAlgebra.ιMulti S p (fun k => kaehlerMap f (v k)) := by
  induction p with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_apply]
  | succ k ih =>
    have h1 : ExteriorAlgebra.ιMulti R (k + 1) v =
        ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R k (Fin.tail v) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    have h2 : ExteriorAlgebra.ιMulti S (k + 1) (fun j => kaehlerMap f (v j)) =
        ExteriorAlgebra.ι S (kaehlerMap f (v 0)) *
          ExteriorAlgebra.ιMulti S k (fun j => kaehlerMap f (Fin.tail v j)) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [h1, h2, map_mul, deRhamAlgMap_ι, ih (Fin.tail v)]

omit [CharZero K] in
@[simp] lemma projSubset_ι {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R)) (T : Finset ι)
    (ω : KaehlerDifferential K R) :
    projSubset b T (ExteriorAlgebra.ι R ω) =
      ExteriorAlgebra.ι R (∑ i ∈ T, b.coord i ω • b i) := by
  simp [projSubset]

omit [CharZero K] in
lemma projSubset_univ {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R)) (x : DeRhamAlg K R) :
    projSubset b Finset.univ x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => exact AlgHom.commutes _ a
  | ι ω =>
    rw [projSubset_ι]
    congr 1
    exact b.sum_repr ω
  | add x y hx hy => rw [map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, hx, hy]

omit [CharZero K] in
lemma projSubset_empty {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R)) (x : DeRhamAlg K R) :
    ∃ c : R, projSubset b ∅ x = algebraMap R (DeRhamAlg K R) c := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => exact ⟨a, AlgHom.commutes _ a⟩
  | ι ω => exact ⟨0, by rw [projSubset_ι, Finset.sum_empty, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
    exact ⟨cx + cy, by rw [map_add, hcx, hcy, map_add]⟩
  | mul x y hx hy =>
    obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
    exact ⟨cx * cy, by rw [map_mul, hcx, hcy, map_mul]⟩

omit [CharZero K] in
lemma projKer_comp_projSubset_insert {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    {a : ι} {s : Finset ι} (ha : a ∉ s) (x : DeRhamAlg K R) :
    projKer (b.coord a) (b a) (projSubset b (insert a s) x) = projSubset b s x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | ι ω =>
    rw [projSubset_ι, projKer_ι, projSubset_ι, Finset.sum_insert ha]
    have hcoord : b.coord a (b.coord a ω • b a + ∑ i ∈ s, b.coord i ω • b i) = b.coord a ω := by
      rw [map_add, map_smul, map_sum]
      have hba : b.coord a (b a) = 1 := by simp [Module.Basis.coord_apply]
      rw [hba, smul_eq_mul, mul_one]
      have hs0 : ∑ i ∈ s, b.coord a (b.coord i ω • b i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hbi : b.coord a (b i) = 0 := by simp [Module.Basis.coord_apply, Ne.symm hia]
          rw [map_smul, hbi, smul_zero]
      rw [hs0, add_zero]
    rw [hcoord, add_sub_cancel_left]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

omit [CharZero K] in
lemma projSubset_interiorContraction_insert {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    {a : ι} {s : Finset ι} (ha : a ∉ s) (x : DeRhamAlg K R) :
    projSubset b s (interiorContraction (b.coord a) (projSubset b (insert a s) x)) =
      interiorContraction (b.coord a) (projSubset b (insert a s) x) := by
  have hfix_sub : ∀ y : DeRhamAlg K R, projSubset b s (projSubset b s y) = projSubset b s y := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
    | ι ω =>
      rw [projSubset_ι, projSubset_ι]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      rw [map_sum, Finset.sum_eq_single j]
      · have hbj : b.coord j (b j) = 1 := by simp [Module.Basis.coord_apply]
        rw [map_smul, hbj, smul_eq_mul, mul_one]
      · intro i _ hij
        have hbi : b.coord j (b i) = 0 := by simp [Module.Basis.coord_apply, Ne.symm hij]
        rw [map_smul, hbi, smul_zero]
      · intro h; exact absurd hj h
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  have hsplit_ι : ∀ y : DeRhamAlg K R,
      interiorContraction (b.coord a) (projSubset b (insert a s) y) =
        projSubset b s (interiorContraction (b.coord a) (projSubset b (insert a s) y)) := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes, interiorContraction_algebraMap, map_zero]
    | ι ω =>
      rw [projSubset_ι, interiorContraction_ι, AlgHom.commutes]
    | add u v hu hv =>
      rw [map_add, map_add, map_add, ← hu, ← hv]
    | mul u v hu hv =>
      have hpar : ∀ z : DeRhamAlg K R,
          projSubset b s (deRhamParity K R z) = deRhamParity K R (projSubset b s z) := by
        intro z
        induction z using ExteriorAlgebra.induction with
        | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
        | ι ω => rw [deRhamParity_ι, map_neg, projSubset_ι, deRhamParity_ι]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | mul p q hp hq => rw [map_mul, map_mul, map_mul, map_mul, hp, hq]
      -- Write `u' = Π_a(u') + ι(b a) * ι_a(u')` where `Π_a(u') = projSubset b s u`!
      set u' := projSubset b (insert a s) u
      set v' := projSubset b (insert a s) v
      have hu_split : u' = projSubset b s u + ExteriorAlgebra.ι R (b a) * interiorContraction (b.coord a) u' := by
        rw [← projKer_comp_projSubset_insert b ha u]
        exact (projKer_add_wedge_contraction (b.coord a) (b a) u').symm
      have hv_split : v' = projSubset b s v + ExteriorAlgebra.ι R (b a) * interiorContraction (b.coord a) v' := by
        rw [← projKer_comp_projSubset_insert b ha v]
        exact (projKer_add_wedge_contraction (b.coord a) (b a) v').symm
      have hPa : projSubset b s (ExteriorAlgebra.ι R (b a)) = 0 := by
        rw [projSubset_ι]
        have hs0 : ∑ i ∈ s, b.coord i (b a) • b i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hia : i ≠ a := fun h => ha (h ▸ hi)
            rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hia, zero_smul]
        rw [hs0, map_zero]
      have hPu' : projSubset b s u' = projSubset b s u := by
        conv_lhs => rw [hu_split]
        rw [map_add, map_mul, hPa, zero_mul, add_zero, hfix_sub]
      have hPv' : projSubset b s v' = projSubset b s v := by
        conv_lhs => rw [hv_split]
        rw [map_add, map_mul, hPa, zero_mul, add_zero, hfix_sub]
      rw [map_mul, interiorContraction_mul]
      change interiorContraction (b.coord a) u' * v' +
          deRhamParity K R u' * interiorContraction (b.coord a) v' =
        projSubset b s (interiorContraction (b.coord a) u' * v' +
          deRhamParity K R u' * interiorContraction (b.coord a) v')
      rw [map_add, map_mul, map_mul, hpar, hPu', hPv', ← hu, ← hv]
      -- Now substitute `u' = P u + ι(b a) * iu` and `v' = P v + ι(b a) * iv` on the LHS!
      set iu := interiorContraction (b.coord a) u'
      set iv := interiorContraction (b.coord a) v'
      have hcomm : iu * ExteriorAlgebra.ι R (b a) =
          ExteriorAlgebra.ι R (b a) * deRhamParity K R iu := by
        have h1 := deRhamParity_mul_ι_comm K R (deRhamParity K R iu) (b a)
        rwa [deRhamParity_apply_self] at h1
      rw [hv_split, hu_split, mul_add, map_add, map_mul, deRhamParity_ι, add_mul, ← mul_assoc,
          hcomm, neg_mul, neg_mul, add_assoc]
      have hcancel :
          ExteriorAlgebra.ι R (b a) * deRhamParity K R iu * iv +
          (deRhamParity K R (projSubset b s u) * iv +
            -(ExteriorAlgebra.ι R (b a) * deRhamParity K R iu * iv)) =
          deRhamParity K R (projSubset b s u) * iv := by abel
      rw [hcancel]
  exact (hsplit_ι x).symm

omit [CharZero K] in
/-- General injectivity lemma: if `R → S` is an injective `K`-alg hom carrying a finite basis
`bR` of `Ω¹_{R/K}` to a basis `bS` of `Ω¹_{S/K}`, then `deRhamAlgMap f` is injective! -/
lemma deRhamAlgMap_injective_of_basis {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bR : Module.Basis ι R (KaehlerDifferential K R))
    (bS : Module.Basis ι S (KaehlerDifferential K S))
    (f : R →ₐ[K] S) (hf_inj : Function.Injective f)
    (hf_b : ∀ i, kaehlerMap f (bR i) = bS i) :
    Function.Injective (deRhamAlgMap f) := by
  -- First prove `deRhamAlgMap f` commutes with `interiorContraction (bR.coord i)`!
  have hcoord : ∀ (i : ι) (ω : KaehlerDifferential K R),
      bS.coord i (kaehlerMap f ω) = f (bR.coord i ω) := fun i ω => by
    have hrep := (bR.sum_repr ω).symm
    rw [hrep, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kaehlerMap_smul, map_smul, map_smul, hf_b j, smul_eq_mul, smul_eq_mul, map_mul]
    by_cases hji : j = i
    · subst hji; simp [Module.Basis.coord_apply]
    · simp [Module.Basis.coord_apply, Ne.symm hji]
  have hcontr : ∀ (i : ι) (x : DeRhamAlg K R),
      interiorContraction (bS.coord i) (deRhamAlgMap f x) =
        deRhamAlgMap f (interiorContraction (bR.coord i) x) := fun i x => by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
          map_zero]
    | ι ω =>
      rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι,
          deRhamAlgMap_algebraMap, hcoord i ω]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul x y hx hy =>
      rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
          hx, hy, deRhamAlgMap_parity]
  -- Augmentation `εS : DeRhamAlg K S →ₐ[S] S` sending `ι ↦ 0`
  let εS : DeRhamAlg K S →ₐ[S] S := ExteriorAlgebra.lift S ⟨0, fun _ => by simp⟩
  -- Induct on `T : Finset ι`: `projSubset bR T x = x → deRhamAlgMap f x = 0 → x = 0`!
  have hkill : ∀ (T : Finset ι) (x : DeRhamAlg K R),
      projSubset bR T x = x → deRhamAlgMap f x = 0 → x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro x hx hfx
      obtain ⟨c, hc⟩ := projSubset_empty bR x
      rw [hx] at hc
      rw [hc] at hfx ⊢
      have hε := congrArg εS hfx
      rw [map_zero, deRhamAlgMap_algebraMap, AlgHom.commutes] at hε
      change f c = 0 at hε
      rw [hf_inj (hε.trans (map_zero f).symm), map_zero]
    | insert a s ha ih =>
      intro x hx hfx
      have hsplit := (projKer_add_wedge_contraction (bR.coord a) (bR a) x).symm
      set x₀ := projKer (bR.coord a) (bR a) x
      set x₁ := interiorContraction (bR.coord a) x
      have hx₁_sub : projSubset bR s x₁ = x₁ := by
        rw [show x₁ = interiorContraction (bR.coord a) (projSubset bR (insert a s) x) by rw [hx]]
        exact projSubset_interiorContraction_insert bR ha x
      have hfx₁ : deRhamAlgMap f x₁ = 0 := by
        rw [← hcontr a x, hfx, map_zero]
      have hx₁0 : x₁ = 0 := ih x₁ hx₁_sub hfx₁
      have hx_eq : x = x₀ := by rw [hsplit, hx₁0, mul_zero, add_zero]
      have hx₀_sub : projSubset bR s x₀ = x₀ := by
        have h1 : x₀ = projSubset bR s x := by
          rw [← projKer_comp_projSubset_insert bR ha x, hx]
        rw [h1]
        -- `projSubset bR s` is idempotent:
        have hidem : ∀ y : DeRhamAlg K R, projSubset bR s (projSubset bR s y) = projSubset bR s y := by
          intro y
          induction y using ExteriorAlgebra.induction with
          | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
          | ι ω =>
            rw [projSubset_ι, projSubset_ι]; congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            congr 1
            rw [map_sum, Finset.sum_eq_single j]
            · have hbj : bR.coord j (bR j) = 1 := by simp [Module.Basis.coord_apply]
              rw [map_smul, hbj, smul_eq_mul, mul_one]
            · intro i _ hij
              have hbi : bR.coord j (bR i) = 0 := by simp [Module.Basis.coord_apply, Ne.symm hij]
              rw [map_smul, hbi, smul_zero]
            · intro h; exact absurd hj h
          | add u v hu hv => rw [map_add, map_add, hu, hv]
          | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
        exact hidem x
      rw [hx_eq] at hfx ⊢
      exact ih x₀ hx₀_sub hfx
  rw [injective_iff_map_eq_zero]
  intro x hfx
  exact hkill Finset.univ x (projSubset_univ bR x) hfx

end DeckProofs

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.CyclicDeckProp.{u} where
  zeta_ne_one := @FptCyclicHomotopy.zeta_ne_one.{u}
  one_sub_three_mul_ne_zero := @FptCyclicHomotopy.one_sub_three_mul_ne_zero.{u}
  D_ofBase_h := @FptCyclicHomotopy.D_ofBase_h.{u}
  exteriorPower_basis_induction := @FptCyclicHomotopy.exteriorPower_basis_induction.{u, u, 0}
  exteriorPower_basis_add_induction := @FptCyclicHomotopy.exteriorPower_basis_add_induction.{u, u, 0}
  deckDeRhamAlg_cube := @FptCyclicHomotopy.deckDeRhamAlg_cube.{u}
  deckDeRhamChain_cube := @FptCyclicHomotopy.deckDeRhamChain_cube.{u}
  deckDeRhamAlg_parity := @FptCyclicHomotopy.deckDeRhamAlg_parity.{u}
  deckDeRhamAlg_du := @FptCyclicHomotopy.deckDeRhamAlg_du.{u}
  deckDeRhamAlg_D_ofBase := @FptCyclicHomotopy.deckDeRhamAlg_D_ofBase.{u}
  deckProjAlg_smul_ofBase := @FptCyclicHomotopy.deckProjAlg_smul_ofBase.{u}
  deckProjAlg_of_eq := @FptCyclicHomotopy.deckProjAlg_of_eq.{u}
  deckProjAlg_eigen := @FptCyclicHomotopy.deckProjAlg_eigen.{u}
  deckProj_coeff_zeta := @FptCyclicHomotopy.deckProj_coeff_zeta.{u}
  deckProj_coeff_one := @FptCyclicHomotopy.deckProj_coeff_one.{u}
  deckProj_coeff_zetaSq := @FptCyclicHomotopy.deckProj_coeff_zetaSq.{u}
  deckProjAlg_smul_of_fix := @FptCyclicHomotopy.deckProjAlg_smul_of_fix.{u}
  deckProjAlg_smul_of_zeta := @FptCyclicHomotopy.deckProjAlg_smul_of_zeta.{u}
  deRhamAlgMap_ιMulti := @FptCyclicHomotopy.deRhamAlgMap_ιMulti.{u}
  projSubset_ι := @FptCyclicHomotopy.projSubset_ι.{u, 0}
  projSubset_univ := @FptCyclicHomotopy.projSubset_univ.{u, 0}
  projSubset_empty := @FptCyclicHomotopy.projSubset_empty.{u, 0}
  projKer_comp_projSubset_insert := @FptCyclicHomotopy.projKer_comp_projSubset_insert.{u, 0}
  projSubset_interiorContraction_insert := @FptCyclicHomotopy.projSubset_interiorContraction_insert.{u, 0}
  deRhamAlgMap_injective_of_basis := @FptCyclicHomotopy.deRhamAlgMap_injective_of_basis.{u, 0}
