-- Prove2me | solution 1 for AdvFTQC.HomProduct.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:24:50.842547+00:00
-- url     : https://prove2.me/submissions/67480add-ab9c-4df5-b781-291331a0e6d6

import Mathlib
import Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes
import Definitions.hex_4c.hex_61.Def_AdvFTQC_HomProduct_HomologicalProduct
import Theorems.hex_a8.hex_41.Thm_AdvFTQC_HomProduct_corollary_A_4
import Theorems.hex_12.hex_c2.Thm_AdvFTQC_HomProduct_proposition_A_3
import Theorems.hex_51.hex_b3.Thm_AdvFTQC_Codes_theorem_4_2
import Theorems.hex_95.hex_91.Thm_AdvFTQC_Codes_lemma_4_6
import Theorems.hex_b9.hex_b3.Thm_AdvFTQC_Codes_lemma_4_3

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open AdvFTQC.Codes (dual tensorVec tensorCode)
open Matrix
open PiTensorProduct

namespace TA1

variable {F : Type*} [Field F]

section Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N N' : ι → Type*}
  [∀ i, Fintype (N i)] [∀ i, Fintype (N' i)] [∀ i, DecidableEq (N i)] [∀ i, DecidableEq (N' i)]
  (e : ∀ i, N' i ≃ N i)

/-- Coordinate change on one factor. -/
noncomputable def T1 {M M' : Type*} (e1 : M' ≃ M) : (M → F) ≃ₗ[F] (M' → F) :=
  LinearEquiv.funCongrLeft F F e1

/-- Coordinate change on the product. -/
noncomputable def TP : ((∀ i, N i) → F) ≃ₗ[F] ((∀ i, N' i) → F) :=
  LinearEquiv.funCongrLeft F F (Equiv.piCongrRight e)

lemma TP_apply (v : (∀ i, N i) → F) (y : ∀ i, N' i) :
    TP (F := F) e v y = v (fun i => e i (y i)) := rfl

lemma T1_apply {M M' : Type*} (e1 : M' ≃ M) (v : M → F) (y : M') :
    T1 (F := F) e1 v y = v (e1 y) := rfl

lemma TP_tensorVec (c : ∀ i, N i → F) :
    TP (F := F) e (tensorVec c) = tensorVec (fun i => T1 (F := F) (e i) (c i)) := by
  funext y
  rfl

lemma tensorCode_mapTP (W : ∀ i, Submodule F (N i → F)) :
    (tensorCode W).map (TP (F := F) e : ((∀ i, N i) → F) →ₗ[F] ((∀ i, N' i) → F)) =
      tensorCode (fun i => (W i).map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F))) := by
  unfold tensorCode
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨w, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun i => T1 (F := F) (e i) (c i), fun i => Submodule.mem_map_of_mem (hc i), ?_⟩
    exact TP_tensorVec e c
  · rintro ⟨c', hc', rfl⟩
    have hc'' : ∀ i, ∃ c, c ∈ W i ∧ T1 (F := F) (e i) c = c' i := by
      intro i
      obtain ⟨c, hc, h⟩ := Submodule.mem_map.mp (hc' i)
      exact ⟨c, hc, h⟩
    choose c hc hceq using hc''
    refine ⟨tensorVec c, ⟨c, hc, rfl⟩, ?_⟩
    show TP e (tensorVec c) = _
    rw [TP_tensorVec]
    congr 1
    funext i
    exact hceq i

lemma dot_T {M M' : Type*} [Fintype M] [Fintype M'] (e1 : M' ≃ M) (v w : M → F) :
    T1 (F := F) e1 v ⬝ᵥ T1 e1 w = v ⬝ᵥ w := by
  unfold dotProduct
  simp only [T1_apply]
  exact Equiv.sum_comp e1 (fun x => v x * w x)

lemma dual_mapT {M M' : Type*} [Fintype M] [Fintype M'] (e1 : M' ≃ M) (W : Submodule F (M → F)) :
    dual (W.map (T1 (F := F) e1 : (M → F) →ₗ[F] (M' → F))) =
      (dual W).map (T1 (F := F) e1 : (M → F) →ₗ[F] (M' → F)) := by
  ext x
  rw [Submodule.mem_map_equiv]
  constructor
  · intro hx w hw
    have := hx (T1 e1 w) (Submodule.mem_map_of_mem hw)
    rw [← dot_T e1, LinearEquiv.apply_symm_apply]
    exact this
  · intro hx c hc
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc
    have := hx w hw
    rw [← dot_T e1, LinearEquiv.apply_symm_apply] at this
    exact this

lemma TP_eq_T1 : (TP (F := F) e : ((∀ i, N i) → F) ≃ₗ[F] ((∀ i, N' i) → F)) =
    T1 (Equiv.piCongrRight e) := rfl

lemma hamming_TP [DecidableEq F] (v : (∀ i, N i) → F) : hammingNorm (TP (F := F) e v) = hammingNorm v := by
  unfold hammingNorm
  apply Finset.card_bij' (fun y _ => Equiv.piCongrRight e y)
    (fun x _ => (Equiv.piCongrRight e).symm x)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [TP_apply]
    have : (fun i => e i (((Equiv.piCongrRight e).symm x) i)) = x := by
      funext i
      simp
    rw [this]
    exact hx
  · intro y _
    exact Equiv.symm_apply_apply _ y
  · intro x _
    exact Equiv.apply_symm_apply _ x

/-- Coordinate changes on the factors preserve the X-distance of a subsystem product. -/
lemma xDistance_transport [DecidableEq F] (C : ∀ i, AdvFTQC.Codes.CSSCode F (N i)) :
    (AdvFTQC.Codes.CSSCode.subsystemProduct (fun i =>
        (⟨(C i).CX.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F)),
          (C i).CZ.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F))⟩ :
          AdvFTQC.Codes.CSSCode F (N' i)))).xDistance =
      (AdvFTQC.Codes.CSSCode.subsystemProduct C).xDistance := by
  have hX : (AdvFTQC.Codes.CSSCode.subsystemProduct (fun i =>
        (⟨(C i).CX.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F)),
          (C i).CZ.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F))⟩ :
          AdvFTQC.Codes.CSSCode F (N' i)))).CX =
      (AdvFTQC.Codes.CSSCode.subsystemProduct C).CX.map
        (TP (F := F) e : ((∀ i, N i) → F) →ₗ[F] ((∀ i, N' i) → F)) :=
    (tensorCode_mapTP e (fun i => (C i).CX)).symm
  have hZ : (AdvFTQC.Codes.CSSCode.subsystemProduct (fun i =>
        (⟨(C i).CX.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F)),
          (C i).CZ.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F))⟩ :
          AdvFTQC.Codes.CSSCode F (N' i)))).CZ =
      (AdvFTQC.Codes.CSSCode.subsystemProduct C).CZ.map
        (TP (F := F) e : ((∀ i, N i) → F) →ₗ[F] ((∀ i, N' i) → F)) :=
    (tensorCode_mapTP e (fun i => (C i).CZ)).symm
  unfold AdvFTQC.Codes.CSSCode.xDistance
  rw [hX, hZ, TP_eq_T1, dual_mapT, ← Submodule.map_sup, ← TP_eq_T1]
  apply le_antisymm
  · refine le_iInf₂ (fun c hc => le_iInf (fun hnot => ?_))
    refine (iInf₂_le (TP (F := F) e c) (Submodule.mem_map_of_mem hc)).trans ?_
    refine (iInf_le _ ?_).trans ?_
    · intro hmem
      apply hnot
      rw [TP_eq_T1, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at hmem
      exact hmem
    · exact le_of_eq (by rw [hamming_TP])
  · refine le_iInf₂ (fun c hc => le_iInf (fun hnot => ?_))
    rw [Submodule.mem_map_equiv] at hc
    refine (iInf₂_le ((TP (F := F) e).symm c) hc).trans ?_
    refine (iInf_le _ ?_).trans ?_
    · intro hmem
      apply hnot
      rw [TP_eq_T1, Submodule.mem_map_equiv]
      exact hmem
    · rw [← hamming_TP e ((TP (F := F) e).symm c), LinearEquiv.apply_symm_apply]

lemma zDistance_transport [DecidableEq F] (C : ∀ i, AdvFTQC.Codes.CSSCode F (N i)) :
    (AdvFTQC.Codes.CSSCode.subsystemProduct (fun i =>
        (⟨(C i).CX.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F)),
          (C i).CZ.map (T1 (F := F) (e i) : (N i → F) →ₗ[F] (N' i → F))⟩ :
          AdvFTQC.Codes.CSSCode F (N' i)))).zDistance =
      (AdvFTQC.Codes.CSSCode.subsystemProduct C).zDistance :=
  xDistance_transport e (fun i => (⟨(C i).CZ, (C i).CX⟩ : AdvFTQC.Codes.CSSCode F (N i)))

end Transport

section RS

open Polynomial

variable [Fintype F] [DecidableEq F]

lemma polySpace1_Ico (ℓ : ℕ) :
    AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) ℓ) = Polynomial.degreeLT F ℓ := by
  unfold AdvFTQC.Codes.polySpace1
  rw [Polynomial.degreeLT_eq_span_X_pow]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_Ico, Finset.coe_image, Finset.coe_range,
    Set.mem_Iio]
  constructor
  · rintro ⟨e, ⟨_, he⟩, rfl⟩
    exact ⟨e, by exact_mod_cast he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, ⟨by positivity, by exact_mod_cast he⟩, rfl⟩

lemma finrank_map_inj {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (P : Submodule F V) (hinj : ∀ x ∈ P, f x = 0 → x = 0) :
    Module.finrank F (P.map f) = Module.finrank F P := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y hxy
  have h1 : f.domRestrict P (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h2 := hinj (x - y : ↥P) (x - y).2 h1
  exact sub_eq_zero.mp (Subtype.ext h2)

lemma finrank_weightCode {P : Type*} (β : P → F) (hβ : ∀ x, β x ≠ 0) (W : Submodule F (P → F)) :
    Module.finrank F (AdvFTQC.Codes.weightCode β W) = Module.finrank F W := by
  unfold AdvFTQC.Codes.weightCode
  apply finrank_map_inj
  intro x _ hx
  funext p
  have := congrFun hx p
  simp only [AdvFTQC.Codes.hadamardMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_left (hβ p)

lemma evalOn1_inj (E : Finset F) (ℓ : ℕ) (hℓ : ℓ ≤ E.card) :
    ∀ p ∈ Polynomial.degreeLT F ℓ, AdvFTQC.Codes.evalOn1 F E p = 0 → p = 0 := by
  intro p hp h0
  rw [Polynomial.mem_degreeLT] at hp
  apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero E
  · exact lt_of_lt_of_le hp (by exact_mod_cast hℓ)
  · intro x hx
    have := congrFun h0 ⟨x, hx⟩
    simpa [AdvFTQC.Codes.evalOn1] using this

/-- The dimension of the evaluation code of degree `< ℓ` polynomials. -/
lemma finrank_RS (E : Finset F) (β : E → F) (hβ : ∀ x, β x ≠ 0) (ℓ : ℕ) (hℓ : ℓ ≤ E.card) :
    Module.finrank F (AdvFTQC.Codes.weightCode β
      ((AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) ℓ)).map (AdvFTQC.Codes.evalOn1 F E))) = ℓ := by
  rw [finrank_weightCode β hβ, polySpace1_Ico,
    finrank_map_inj _ _ (evalOn1_inj E ℓ hℓ), (Polynomial.degreeLTEquiv F ℓ).finrank_eq,
    Module.finrank_fin_fun]

/-- The dimension of the evaluation code of degree `< ℓ` polynomials vanishing on `A`. -/
lemma finrank_RSvan (E A : Finset F) (β : E → F) (hβ : ∀ x, β x ≠ 0) (ℓ : ℕ) (hℓ : ℓ ≤ E.card)
    (hA : A.card ≤ ℓ) :
    Module.finrank F (AdvFTQC.Codes.weightCode β
      ((AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) ℓ) (A : Set F)).map
        (AdvFTQC.Codes.evalOn1 F E))) = ℓ - A.card := by
  rw [finrank_weightCode β hβ]
  have hle : AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) ℓ) (A : Set F) ≤
      Polynomial.degreeLT F ℓ := by
    rw [← polySpace1_Ico]
    exact inf_le_left
  rw [finrank_map_inj _ _ (fun p hp => evalOn1_inj E ℓ hℓ p (hle hp))]
  -- the evaluation map at `A` on `degreeLT ℓ`
  let φ : Polynomial.degreeLT F ℓ →ₗ[F] (A → F) :=
    (LinearMap.pi fun a : A => Polynomial.leval (a : F)) ∘ₗ (Polynomial.degreeLT F ℓ).subtype
  have hsurj : Function.Surjective φ := by
    intro v
    let r : F → F := fun x => if h : x ∈ A then v ⟨x, h⟩ else 0
    have hdeg : (Lagrange.interpolate A id r).degree < A.card :=
      Lagrange.degree_interpolate_lt r (Set.injOn_id _)
    refine ⟨⟨Lagrange.interpolate A id r, ?_⟩, ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact lt_of_lt_of_le hdeg (by exact_mod_cast hA)
    · funext a
      simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.pi_apply, Polynomial.leval_apply]
      have := Lagrange.eval_interpolate_at_node r (Set.injOn_id (A : Set F)) a.2
      simp only [id] at this
      rw [this]
      simp [r, a.2]
  have hker : Module.finrank F (LinearMap.ker φ) = ℓ - A.card := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, (Polynomial.degreeLTEquiv F ℓ).finrank_eq, Module.finrank_fin_fun] at h1
    omega
  have hmap : AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) ℓ) (A : Set F) =
      (LinearMap.ker φ).map (Polynomial.degreeLT F ℓ).subtype := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨p, hle hp⟩, ?_, rfl⟩
      show φ ⟨p, hle hp⟩ = 0
      funext a
      have h2 := (Submodule.mem_inf.mp hp).2
      rw [Submodule.mem_iInf] at h2
      have h3 := h2 a
      rw [Submodule.mem_iInf] at h3
      have h4 := h3 a.2
      rw [LinearMap.mem_ker] at h4
      simpa [φ] using h4
    · rintro ⟨q, hq, rfl⟩
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [polySpace1_Ico]
        exact q.2
      · rw [Submodule.mem_iInf]
        intro a
        rw [Submodule.mem_iInf]
        intro ha
        rw [LinearMap.mem_ker]
        have := congrFun (LinearMap.mem_ker.mp hq) ⟨a, ha⟩
        simpa [φ] using this
  rw [hmap, finrank_map_inj _ _ (fun x _ hx => by simpa using hx), hker]

end RS

section Duals

lemma dual_anti {N : Type*} [Fintype N] {A B : Submodule F (N → F)} (h : A ≤ B) :
    dual B ≤ dual A := fun x hx c hc => hx c (h hc)

lemma finrank_dual {N : Type*} [Fintype N] [DecidableEq N] (W : Submodule F (N → F)) :
    Module.finrank F W + Module.finrank F (dual W) = Fintype.card N := by
  set b := Pi.basisFun F N with hb
  have key : ∀ x w : N → F, b.toDual x w = x ⬝ᵥ w := by
    intro x w
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    simp only [map_smul, Module.Basis.toDual_apply_left, smul_eq_mul, hb, Pi.basisFun_repr,
      dotProduct]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hdual : dual W = W.dualAnnihilator.comap
      (b.toDualEquiv : (N → F) →ₗ[F] Module.Dual F (N → F)) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    constructor
    · intro hx w hw
      rw [LinearEquiv.coe_coe, Module.Basis.toDualEquiv_apply, key]
      exact hx w hw
    · intro hx w hw
      have := hx w hw
      rw [LinearEquiv.coe_coe, Module.Basis.toDualEquiv_apply, key] at this
      exact this
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h2 : Module.finrank F (dual W) = Module.finrank F W.dualAnnihilator := by
    rw [hdual, Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  rw [h2, h1, Module.finrank_fintype_fun_eq_card]

lemma dual_dual {N : Type*} [Fintype N] [DecidableEq N] (W : Submodule F (N → F)) :
    dual (dual W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw x hx
    rw [dotProduct_comm]
    exact hx w hw
  · have h1 := finrank_dual W
    have h2 := finrank_dual (dual W)
    omega


lemma exists_matrix [Fintype F] (n r : ℕ) (W : Submodule F (Fin n → F))
    (hW : Module.finrank F W = r) :
    ∃ H : Matrix (Fin r) (Fin n) F, H.rank = r ∧ LinearMap.ker H.mulVecLin = dual W ∧
      ∀ j, (fun c => H j c) ∈ W := by
  let b := Module.finBasisOfFinrankEq F W hW
  have hspan : Submodule.span F (Set.range (fun j => (b j : Fin n → F))) = W := by
    have h1 : Set.range (fun j => (b j : Fin n → F)) = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [h1, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨Matrix.of (fun j => (b j : Fin n → F)), ?_, ?_, fun j => (b j).2⟩
  · rw [Matrix.rank_eq_finrank_span_row]
    show Module.finrank F (Submodule.span F (Set.range (fun j => (b j : Fin n → F)))) = r
    rw [hspan, hW]
  · ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hx w hw
      rw [← hspan] at hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        have := congrFun hx j
        simp only [Matrix.mulVec, Pi.zero_apply, Matrix.of_apply] at this
        rw [dotProduct_comm]
        exact this
      | zero => simp
      | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
      | smul c y _ hy => rw [dotProduct_smul, hy, smul_zero]
    · intro hx
      funext j
      simp only [Matrix.mulVec, Pi.zero_apply, Matrix.of_apply]
      rw [dotProduct_comm]
      exact hx _ (b j).2

lemma dual_range_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n F) :
    dual (LinearMap.range M.mulVecLin) = LinearMap.ker Mᵀ.mulVecLin := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have h : ∀ w : n → F, (Mᵀ *ᵥ v) ⬝ᵥ w = 0 := by
      intro w
      have := hv (M *ᵥ w) ⟨w, rfl⟩
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
      exact this
    funext i
    have := h (Pi.single i 1)
    simpa using this
  · intro hv c hc
    obtain ⟨w, rfl⟩ := hc
    rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv,
      zero_dotProduct]

end Duals

section Boundary

variable {u : ℕ} {N : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

/-- `I ⊗ d ⊗ I` in the direction `i`. -/
def Dir (i : Fin u) (d : Matrix (N i) (N i) F) : Matrix (∀ j, N j) (∀ j, N j) F :=
  Matrix.of fun x y => if (∀ j, j ≠ i → x j = y j) then d (x i) (y i) else 0

lemma singleSectorSum_eq (d : ∀ i, Matrix (N i) (N i) F) :
    AdvFTQC.HomProduct.singleSectorSum d = ∑ i, Dir i (d i) := by
  ext x y
  simp [AdvFTQC.HomProduct.singleSectorSum, Dir, Matrix.sum_apply, Matrix.of_apply]

lemma sum_agree (x : ∀ j, N j) (i : Fin u) (f : (∀ j, N j) → F)
    (hf : ∀ y, ¬ (∀ j, j ≠ i → x j = y j) → f y = 0) :
    ∑ y, f y = ∑ c : N i, f (Function.update x i c) := by
  have hinj : ∀ a ∈ (Finset.univ : Finset (N i)), ∀ a' ∈ (Finset.univ : Finset (N i)),
      Function.update x i a = Function.update x i a' → a = a' := by
    intro a _ a' _ h
    have := congrFun h i
    simpa using this
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (fun a : N i => Function.update x i a))), Finset.sum_image hinj]
  intro z _ hz
  apply hf
  intro hcond
  apply hz
  rw [Finset.mem_image]
  refine ⟨z i, Finset.mem_univ _, ?_⟩
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
  · rw [Function.update_of_ne hk]
    exact hcond k hk

lemma Dir_mul_self (i : Fin u) (d : Matrix (N i) (N i) F) (hd : d * d = 0) :
    Dir i d * Dir i d = 0 := by
  ext x z
  rw [Matrix.mul_apply, sum_agree x i _ (fun y hy => by simp [Dir, Matrix.of_apply, hy])]
  simp only [Dir, Matrix.of_apply, Function.update_self, Matrix.zero_apply]
  have h1 : ∀ c : N i, (∀ j, j ≠ i → x j = Function.update x i c j) :=
    fun c j hj => by rw [Function.update_of_ne hj]
  rw [Finset.sum_congr rfl (fun c _ => by rw [if_pos (h1 c)])]
  by_cases hxz : ∀ j, j ≠ i → x j = z j
  · have h2 : ∀ c : N i, (∀ j, j ≠ i → Function.update x i c j = z j) :=
      fun c j hj => by rw [Function.update_of_ne hj]; exact hxz j hj
    rw [Finset.sum_congr rfl (fun c _ => by rw [if_pos (h2 c)])]
    have := congrFun (congrFun hd (x i)) (z i)
    simpa [Matrix.mul_apply] using this
  · apply Finset.sum_eq_zero
    intro c _
    have h2 : ¬ (∀ j, j ≠ i → Function.update x i c j = z j) := fun h =>
      hxz (fun j hj => by have := h j hj; rwa [Function.update_of_ne hj] at this)
    rw [if_neg h2, mul_zero]

lemma Dir_mul_apply (i j : Fin u) (hij : i ≠ j) (a : Matrix (N i) (N i) F)
    (b : Matrix (N j) (N j) F) (x z : ∀ k, N k) :
    (Dir i a * Dir j b) x z =
      if (∀ k, k ≠ i → k ≠ j → x k = z k) then a (x i) (z i) * b (x j) (z j) else 0 := by
  rw [Matrix.mul_apply, sum_agree x i _ (fun y hy => by simp [Dir, Matrix.of_apply, hy])]
  simp only [Dir, Matrix.of_apply, Function.update_self]
  have h1 : ∀ c : N i, (∀ k, k ≠ i → x k = Function.update x i c k) :=
    fun c k hk => by rw [Function.update_of_ne hk]
  rw [Finset.sum_congr rfl (fun c _ => by rw [if_pos (h1 c)])]
  have hxj : ∀ c : N i, Function.update x i c j = x j := fun c => Function.update_of_ne (Ne.symm hij) _ _
  simp only [hxj]
  by_cases hxz : ∀ k, k ≠ i → k ≠ j → x k = z k
  · rw [if_pos hxz]
    rw [Finset.sum_eq_single (z i)]
    · have hc : ∀ k, k ≠ j → Function.update x i (z i) k = z k := by
        intro k hk
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self]
        · rw [Function.update_of_ne hki]
          exact hxz k hki hk
      rw [if_pos hc]
    · intro c _ hc
      have : ¬ (∀ k, k ≠ j → Function.update x i c k = z k) := by
        intro h
        apply hc
        have := h i hij
        rwa [Function.update_self] at this
      rw [if_neg this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxz]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ (∀ k, k ≠ j → Function.update x i c k = z k) := by
      intro h
      apply hxz
      intro k hki hkj
      have := h k hkj
      rwa [Function.update_of_ne hki] at this
    rw [if_neg this, mul_zero]

lemma Dir_comm (d : ∀ i, Matrix (N i) (N i) F) (i j : Fin u) :
    Dir i (d i) * Dir j (d j) = Dir j (d j) * Dir i (d i) := by
  by_cases hij : i = j
  · subst hij
    rfl
  · ext x z
    rw [Dir_mul_apply i j hij, Dir_mul_apply j i (Ne.symm hij)]
    have hc : (∀ k, k ≠ i → k ≠ j → x k = z k) ↔ (∀ k, k ≠ j → k ≠ i → x k = z k) :=
      ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = z k
    · rw [if_pos h, if_pos (hc.mp h), mul_comm]
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

lemma sq_sum_char2 [CharP F 2] {P : Type*} [Fintype P] [DecidableEq P]
    (D : Fin u → Matrix P P F) (hcomm : ∀ i j, D i * D j = D j * D i) (s : Finset (Fin u)) :
    (∑ i ∈ s, D i) * (∑ i ∈ s, D i) = ∑ i ∈ s, D i * D i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, mul_add, mul_add, ih]
    have hc : (∑ i ∈ s, D i) * D a = D a * ∑ i ∈ s, D i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hcomm i a)
    rw [hc]
    have h2 : D a * (∑ i ∈ s, D i) + D a * (∑ i ∈ s, D i) = 0 := by
      ext x y
      simp only [Matrix.add_apply, Matrix.zero_apply]
      exact CharTwo.add_self_eq_zero _
    calc D a * D a + D a * ∑ i ∈ s, D i + (D a * ∑ i ∈ s, D i + ∑ i ∈ s, D i * D i)
        = D a * D a + ∑ i ∈ s, D i * D i +
            (D a * (∑ i ∈ s, D i) + D a * (∑ i ∈ s, D i)) := by abel
      _ = D a * D a + ∑ i ∈ s, D i * D i := by rw [h2, add_zero]

lemma singleSectorSum_sq [CharP F 2] (d : ∀ i, Matrix (N i) (N i) F) (hd : ∀ i, d i * d i = 0) :
    AdvFTQC.HomProduct.singleSectorSum d * AdvFTQC.HomProduct.singleSectorSum d = 0 := by
  rw [singleSectorSum_eq, sq_sum_char2 (fun i => Dir i (d i)) (Dir_comm d) Finset.univ]
  apply Finset.sum_eq_zero
  intro i _
  exact Dir_mul_self i (d i) (hd i)

end Boundary

section Weight

lemma stabilizerWeight_le [DecidableEq F] {u n : ℕ} (d : ∀ _ : Fin u, Matrix (Fin n) (Fin n) F) :
    AdvFTQC.HomProduct.stabilizerWeight
      (AdvFTQC.HomProduct.singleSectorSum (N := fun _ : Fin u => Fin n) d) ≤ u * n := by
  classical
  unfold AdvFTQC.HomProduct.stabilizerWeight
  have key : ∀ x : Fin u → Fin n, ∀ T : Finset (Fin u → Fin n),
      (∀ y ∈ T, ∃ i, ∀ j, j ≠ i → x j = y j) → T.card ≤ u * n := by
    intro x T hT
    calc T.card ≤ (Finset.univ.biUnion fun i : Fin u =>
          Finset.univ.image fun c : Fin n => Function.update x i c).card := by
          apply Finset.card_le_card
          intro y hy
          obtain ⟨i, hi⟩ := hT y hy
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨y i, Finset.mem_univ _, ?_⟩⟩
          funext j
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
          · rw [Function.update_of_ne hj]
            exact hi j hj
      _ ≤ ∑ i : Fin u, (Finset.univ.image fun c : Fin n => Function.update x i c).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin u, n := by
          apply Finset.sum_le_sum
          intro i _
          exact (Finset.card_image_le).trans (by simp)
      _ = u * n := by simp
  apply max_le
  · apply Finset.sup_le
    intro x _
    apply key x
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      AdvFTQC.HomProduct.singleSectorSum] at hy
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    refine ⟨i, ?_⟩
    by_contra hc
    exact hi (if_neg hc)
  · apply Finset.sup_le
    intro y _
    apply key y
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      AdvFTQC.HomProduct.singleSectorSum] at hx
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine ⟨i, fun j hj => ?_⟩
    by_contra hc
    exact hi (if_neg (fun h => hc (h j hj).symm))

end Weight

section Tower

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The finite set `{x | x ^ M = x}`. -/
def fixSet (M : ℕ) : Finset F := Finset.univ.filter (fun x => x ^ M = x)

lemma mem_fixSet (M : ℕ) (x : F) : x ∈ fixSet M ↔ x ^ M = x := by
  simp [fixSet]

lemma card_fixSet_le (M : ℕ) (hM : 1 < M) : (fixSet (F := F) M).card ≤ M := by
  have hne := FiniteField.X_pow_card_sub_X_ne_zero (K' := F) hM
  calc (fixSet (F := F) M).card ≤ ((X ^ M - X : F[X]).roots.toFinset).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_fixSet] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        simp [hx]
    _ ≤ (X ^ M - X : F[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ M - X : F[X]).natDegree := Polynomial.card_roots' _
    _ = M := FiniteField.X_pow_card_sub_X_natDegree_eq (K' := F) hM

lemma card_fixSet_ge (p : ℕ) [hp : Fact p.Prime] [CharP F p] (m : ℕ) (hm : m ≠ 0)
    (hdvd : m ∣ @Module.finrank (ZMod p) F _ _ (ZMod.algebra F p).toModule) :
    p ^ m ≤ (fixSet (F := F) (p ^ m)).card := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hfr : Module.finrank (ZMod p) (GaloisField p m) = m := GaloisField.finrank p hm
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
    (K := GaloisField p m) (L := F) (by rw [hfr]; exact hdvd)
  haveI := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p m hm
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x => φ x) ?_ ?_
  · intro x _
    rw [Finset.mem_coe, mem_fixSet, ← map_pow, Finset.card_univ, FiniteField.pow_card]
  · intro x _ y _ h
    exact φ.injective h

/-- An element of `F` is fixed by the `|K|^d`-power map, where `d` is its degree over `K`. -/
lemma pow_card_pow_natDegree (K : Subfield F) (a : F) :
    a ^ (Nat.card K ^ (minpoly K a).natDegree) = a := by
  have hint : IsIntegral K a := by
    refine ⟨X ^ Fintype.card F - X, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      rw [degree_X]
      exact_mod_cast Fintype.one_lt_card
    · simp [FiniteField.pow_card]
  have hirr := minpoly.irreducible hint
  have hdvd := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X
    (n := (minpoly K a).natDegree)).mp dvd_rfl
  have h0 : aeval a (X ^ (Nat.card K) ^ (minpoly K a).natDegree - X : K[X]) = 0 :=
    Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval K a)
  simp only [map_sub, map_pow, aeval_X] at h0
  exact sub_eq_zero.mp h0

end Tower

section Chain

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The subfield `{x | x ^ (p ^ m) = x}`. -/
def fixField (p : ℕ) [hp : Fact p.Prime] [CharP F p] (m : ℕ) : Subfield F :=
  haveI : ExpChar F p := ExpChar.prime hp.out
  (iterateFrobenius F p m).eqLocusField (RingHom.id F)

lemma mem_fixField (p : ℕ) [hp : Fact p.Prime] [CharP F p] (m : ℕ) (x : F) :
    x ∈ fixField p m ↔ x ^ (p ^ m) = x := by
  haveI : ExpChar F p := ExpChar.prime hp.out
  show (iterateFrobenius F p m) x = (RingHom.id F) x ↔ _
  rw [iterateFrobenius_def, RingHom.id_apply]

lemma fixField_mono (p : ℕ) [Fact p.Prime] [CharP F p] {m m' : ℕ} (h : m ∣ m') :
    fixField (F := F) p m ≤ fixField p m' := by
  intro x hx
  rw [mem_fixField] at hx ⊢
  obtain ⟨t, rfl⟩ := h
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

lemma natCard_fixField (p : ℕ) [Fact p.Prime] [CharP F p] (m : ℕ) :
    Nat.card (fixField (F := F) p m) = (fixSet (F := F) (p ^ m)).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x => by
    rw [mem_fixField, mem_fixSet])

lemma geom_bound (Q : ℕ) (hQ : 2 ≤ Q) : ∀ m : ℕ, 1 ≤ m →
    ∑ d ∈ Finset.Ico 1 m, Q ^ d + Q ≤ Q ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp
    · rw [Finset.sum_Ico_succ_top (by omega)]
      have := ih hpos
      have h2 : 2 * Q ^ m ≤ Q ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [Nat.one_le_pow m Q (by omega)]
      omega

/-- The nested fields, the evaluation sets and the sets `Aᵢ` of Lemma 4.6. -/
lemma exists_tower (u : ℕ) (k n : Fin u → ℕ) (hk : ∀ i, 0 < k i) (hkn : ∀ i, k i < n i)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : ∀ i, n i ≤ q₀) (n' : Fin u → ℕ)
    (hn' : ∀ i, n i ≤ n' i) (hq : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ K : Fin (u + 1) → Subfield F, Monotone K ∧ K (Fin.last u) = ⊤ ∧
      ∃ A E : Fin u → Finset F, (∀ i, (A i).card = k i ∧ (E i).card = n i) ∧
        (∀ i, ∀ x ∈ E i, x ∈ K 0) ∧
        (∀ i : Fin u, ∀ a ∈ A i, a ∈ K i.succ ∧ n i ≤ (minpoly (K i.castSucc) a).natDegree) ∧
        (∀ i, Disjoint (A i) (E i)) := by
  obtain ⟨p, e, hp, he, rfl⟩ := hq₀
  have hpp : p.Prime := Nat.prime_iff.mpr hp
  haveI : Fact p.Prime := ⟨hpp⟩
  haveI : CharP F p := charP_of_card_eq_prime_pow (f := e * ∏ i, n' i) (by rw [hq, ← pow_mul])
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hfr : Module.finrank (ZMod p) F = e * ∏ i, n' i := by
    have h1 := FiniteField.pow_finrank_eq_card p F
    rw [hq, ← pow_mul] at h1
    exact Nat.pow_right_injective hpp.two_le h1
  -- the exponents `N j = ∏_{i < j} n'ᵢ`
  set NN : ℕ → ℕ := fun j => ∏ i ∈ Finset.univ.filter (fun i : Fin u => (i : ℕ) < j), n' i
    with hNN
  have hn'pos : ∀ i, 1 ≤ n' i := fun i => by have := hk i; have := hkn i; have := hn' i; omega
  have hNNpos : ∀ j, 1 ≤ NN j := fun j =>
    Finset.one_le_prod' (fun i _ => hn'pos i)
  have hNNdvd : ∀ j j', j ≤ j' → NN j ∣ NN j' := by
    intro j j' hjj'
    apply Finset.prod_dvd_prod_of_subset
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hNNtop : NN u = ∏ i, n' i := by
    simp only [hNN]
    congr 1
    ext i
    simp [i.isLt]
  have hNNsucc : ∀ i : Fin u, NN (i + 1) = NN i * n' i := by
    intro i
    have hset : Finset.univ.filter (fun i' : Fin u => (i' : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter (fun i' : Fin u => (i' : ℕ) < i)) := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (h | h)
        · rw [h]; omega
        · omega
    simp only [hNN]
    rw [hset, Finset.prod_insert (by simp), mul_comm]
  have hNNdvdtop : ∀ j, j ≤ u → NN j ∣ ∏ i, n' i := fun j hj => hNNtop ▸ hNNdvd j u hj
  set K : Fin (u + 1) → Subfield F := fun j => fixField p (e * NN j) with hK
  have hKmono : Monotone K := by
    intro j j' hjj'
    exact fixField_mono p (Nat.mul_dvd_mul_left e (hNNdvd j j' hjj'))
  have hKtop : K (Fin.last u) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    show x ∈ fixField p (e * NN (Fin.last u))
    rw [mem_fixField, Fin.val_last, hNNtop, pow_mul, ← hq, FiniteField.pow_card]
  -- cardinalities
  have hQcard : ∀ j, j ≤ u → (fixSet (F := F) (p ^ (e * NN j))).card = p ^ (e * NN j) := by
    intro j hj
    have hm : e * NN j ≠ 0 := Nat.mul_ne_zero (by omega) (by have := hNNpos j; omega)
    apply le_antisymm
    · apply card_fixSet_le
      exact Nat.one_lt_pow hm hpp.one_lt
    · apply card_fixSet_ge p (e * NN j) hm
      rw [hfr]
      exact Nat.mul_dvd_mul_left e (hNNdvdtop j hj)
  have hKcard : ∀ j : Fin (u + 1), Nat.card (K j) = p ^ (e * NN j) := by
    intro j
    show Nat.card (fixField (F := F) p (e * NN j)) = _
    rw [natCard_fixField, hQcard j (by omega)]
  have hQ0 : p ^ (e * NN 0) = p ^ e := by
    have : NN 0 = 1 := by simp [hNN]
    rw [this, mul_one]
  have hQge : ∀ j, p ^ e ≤ p ^ (e * NN j) := fun j =>
    Nat.pow_le_pow_right hpp.pos (Nat.le_mul_of_pos_right e (hNNpos j))
  -- the evaluation sets
  have hEex : ∀ i : Fin u, ∃ E ⊆ fixSet (F := F) (p ^ (e * NN 0)), E.card = n i := by
    intro i
    apply Finset.exists_subset_card_eq
    rw [hQcard 0 (Nat.zero_le _), hQ0]
    exact hq₀n i
  choose E hEsub hEcard using hEex
  -- the sets `Aᵢ`
  have hAex : ∀ i : Fin u, ∃ A ⊆ (fixSet (F := F) (p ^ (e * NN (i + 1)))).filter
      (fun a => n i ≤ (minpoly (K i.castSucc) a).natDegree), A.card = k i := by
    intro i
    apply Finset.exists_subset_card_eq
    set Qi := p ^ (e * NN i) with hQi
    have hQi2 : 2 ≤ Qi := le_trans hpp.two_le (le_trans (Nat.le_self_pow (by omega) p) (hQge i))
    have hKi : Nat.card (K i.castSucc) = Qi := by rw [hKcard]; rfl
    set S := fixSet (F := F) (p ^ (e * NN (i + 1))) with hS
    have hScard : S.card = Qi ^ n' i := by
      rw [hS, hQcard (i + 1) (by omega), hNNsucc i, ← mul_assoc, pow_mul, hQi]
    have hbad : (S.filter (fun a => ¬ n i ≤ (minpoly (K i.castSucc) a).natDegree)).card ≤
        ∑ d ∈ Finset.Ico 1 (n i), Qi ^ d := by
      calc (S.filter (fun a => ¬ n i ≤ (minpoly (K i.castSucc) a).natDegree)).card
          ≤ ((Finset.Ico 1 (n i)).biUnion (fun d => fixSet (F := F) (Qi ^ d))).card := by
            apply Finset.card_le_card
            intro a ha
            simp only [Finset.mem_filter, not_le] at ha
            rw [Finset.mem_biUnion]
            have hint : IsIntegral (K i.castSucc) a := by
              refine ⟨X ^ Fintype.card F - X, ?_, ?_⟩
              · apply Polynomial.monic_X_pow_sub
                rw [degree_X]
                exact_mod_cast Fintype.one_lt_card
              · simp [FiniteField.pow_card]
            refine ⟨(minpoly (K i.castSucc) a).natDegree, ?_, ?_⟩
            · rw [Finset.mem_Ico]
              exact ⟨minpoly.natDegree_pos hint, ha.2⟩
            · rw [mem_fixSet, ← hKi]
              exact pow_card_pow_natDegree _ a
        _ ≤ ∑ d ∈ Finset.Ico 1 (n i), (fixSet (F := F) (Qi ^ d)).card := Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Ico 1 (n i), Qi ^ d := by
            apply Finset.sum_le_sum
            intro d hd
            rw [Finset.mem_Ico] at hd
            exact card_fixSet_le _ (Nat.one_lt_pow (by omega) (by omega))
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S) (fun a => n i ≤ (minpoly (K i.castSucc) a).natDegree)
    have hgeom := geom_bound Qi hQi2 (n i) (by have := hk i; have := hkn i; omega)
    have hpow : Qi ^ n i ≤ Qi ^ n' i := Nat.pow_le_pow_right (by omega) (hn' i)
    have hk' : k i ≤ Qi := by
      have := hkn i
      have := hq₀n i
      have := hQge i
      omega
    omega
  choose A hAsub hAcard using hAex
  refine ⟨K, hKmono, hKtop, A, E, fun i => ⟨hAcard i, hEcard i⟩, ?_, ?_, ?_⟩
  · intro i x hx
    have := hEsub i hx
    rw [mem_fixSet] at this
    show x ∈ fixField p (e * NN 0)
    rw [mem_fixField]
    exact this
  · intro i a ha
    have h1 := hAsub i ha
    rw [Finset.mem_filter, mem_fixSet] at h1
    refine ⟨?_, h1.2⟩
    show a ∈ fixField p (e * NN (i.succ : Fin (u + 1)))
    rw [mem_fixField, Fin.val_succ]
    exact h1.1
  · intro i
    rw [Finset.disjoint_left]
    intro a haA haE
    have h1 := (hAsub i haA)
    rw [Finset.mem_filter] at h1
    have hE0 : a ∈ K 0 := by
      have := hEsub i haE
      rw [mem_fixSet] at this
      show a ∈ fixField p (e * NN 0)
      rw [mem_fixField]
      exact this
    have hEi : a ∈ K i.castSucc := hKmono (Fin.zero_le _) hE0
    have hdeg : (minpoly (K i.castSucc) a).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨⟨a, hEi⟩, rfl⟩
    have := h1.2
    have := hkn i
    have := hk i
    omega

end Chain


lemma hp_one_le_xDistance [DecidableEq F] {N : Type*} [Fintype N]
    (C : AdvFTQC.HomProduct.CSSCode F N) : (1 : ℕ∞) ≤ C.xDistance := by
  unfold AdvFTQC.HomProduct.CSSCode.xDistance
  refine le_iInf₂ (fun c _ => le_iInf (fun hnot => ?_))
  have hc0 : c ≠ 0 := fun h => hnot (h ▸ (dual C.CZ).zero_mem)
  have : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  exact_mod_cast this

lemma hp_one_le_zDistance [DecidableEq F] {N : Type*} [Fintype N]
    (C : AdvFTQC.HomProduct.CSSCode F N) : (1 : ℕ∞) ≤ C.zDistance :=
  hp_one_le_xDistance (⟨C.CZ, C.CX⟩ : AdvFTQC.HomProduct.CSSCode F N)

section Bounds

variable [Fintype F] [DecidableEq F]

lemma dist_bounds (u : ℕ) (hu : 0 < u) (k n r : ℕ) (hn : n = k + 2 * r) (hr1 : 0 < k + r)
    (A E : Fin u → Finset F) (hAE : ∀ i, (A i).card = k ∧ (E i).card = n)
    (hdisj : ∀ i, Disjoint (A i) (E i)) (K : Fin (u + 1) → Subfield F) (hK : Monotone K)
    (hKtop : K (Fin.last u) = ⊤) (hE : ∀ i, ∀ x ∈ E i, x ∈ K 0)
    (hA : ∀ i : Fin u, ∀ a ∈ A i, a ∈ K i.succ ∧ r + 1 ≤ (minpoly (K i.castSucc) a).natDegree) :
    (((r + 1) ^ u : ℕ) : ℕ∞) ≤
        (⟨fun _ => k + r, A, E, fun _ _ => 1⟩ : AdvFTQC.Codes.PolyEvalData F (Fin u)).code.xDistance ∧
      (((r + 1) ^ u : ℕ) : ℕ∞) ≤
        (⟨fun _ => k + r, A, E, fun _ _ => 1⟩ : AdvFTQC.Codes.PolyEvalData F (Fin u)).code.zDistance := by
  set D : AdvFTQC.Codes.PolyEvalData F (Fin u) := ⟨fun _ => k + r, A, E, fun _ _ => 1⟩ with hD
  have hWD : D.WellDefined := by
    intro i
    refine ⟨hr1, hdisj i, ?_, ?_, fun _ => one_ne_zero⟩
    · show (A i).card ≤ k + r
      rw [(hAE i).1]
      omega
    · show k + r ≤ (E i).card
      rw [(hAE i).2]
      omega
  have hprod : ∀ f : Fin u → ℕ, (∀ i, f i = r + 1) → ∏ i, f i = (r + 1) ^ u := by
    intro f hf
    rw [Finset.prod_congr rfl (fun i _ => hf i)]
    simp
  constructor
  · have h46 := AdvFTQC.Codes.lemma_4_6 u hu D hWD K hK hKtop hE (by
      intro i a ha
      refine ⟨(hA i a ha).1, ?_⟩
      show k + r - (A i).card + 1 ≤ _
      rw [(hAE i).1]
      have := (hA i a ha).2
      omega)
    rw [hprod _ (fun i => by show k + r - (A i).card + 1 = r + 1; rw [(hAE i).1]; omega)] at h46
    exact h46
  · obtain ⟨β', hβ', hswap⟩ := AdvFTQC.Codes.lemma_4_3 u hu D hWD
    set D3 : AdvFTQC.Codes.PolyEvalData F (Fin u) :=
      { D with ℓ := fun i => (D.E i).card + (D.A i).card - D.ℓ i, β := β' } with hD3
    have hl3 : ∀ i, D3.ℓ i = k + r := by
      intro i
      show (E i).card + (A i).card - (k + r) = k + r
      rw [(hAE i).1, (hAE i).2]
      omega
    have hWD3 : D3.WellDefined := by
      intro i
      refine ⟨?_, hdisj i, ?_, ?_, hβ' i⟩
      · rw [hl3]
        exact hr1
      · rw [hl3]
        show (A i).card ≤ k + r
        rw [(hAE i).1]
        omega
      · rw [hl3]
        show k + r ≤ (E i).card
        rw [(hAE i).2]
        omega
    have h46 := AdvFTQC.Codes.lemma_4_6 u hu D3 hWD3 K hK hKtop hE (by
      intro i a ha
      refine ⟨(hA i a ha).1, ?_⟩
      rw [hl3]
      show k + r - (A i).card + 1 ≤ _
      rw [(hAE i).1]
      have := (hA i a ha).2
      omega)
    rw [hprod _ (fun i => by rw [hl3]; show k + r - (A i).card + 1 = r + 1; rw [(hAE i).1]; omega)]
      at h46
    have hz : D.code.zDistance = D3.code.xDistance := by
      rw [hswap]
      rfl
    rw [hz]
    exact h46

end Bounds

end TA1

open AdvFTQC.HomProduct TA1 in
theorem solution (u k n q₀ : ℕ) (n' : Fin u → ℕ) (hkn : k < n) (hpar : k % 2 = n % 2)
    (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀) (hn' : ∀ i, n ≤ n' i) (hq₀even : 2 ∣ q₀)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ (r : Fin u → ℕ) (HX : ∀ i, Matrix (Fin (r i)) (Fin n) F)
      (HZ : ∀ i, Matrix (Fin (r i)) (Fin n) F),
      (∀ i, IsHomProductFactor (HX i) (HZ i)) ∧
      (homologicalProduct HX HZ).IsNonSubsystem ∧
      Fintype.card (∀ _ : Fin u, Fin n) = n ^ u ∧
      (homologicalProduct HX HZ).dimension = k ^ u ∧
      ((((n - k) / 2 + 1) ^ u : ℕ) : ℕ∞) ≤ (homologicalProduct HX HZ).distance ∧
      stabilizerWeight (homBoundary HX HZ) ≤ u * n := by
  classical
  set r := (n - k) / 2 with hr
  set ℓ := k + r with hℓ
  have hn2 : n = k + 2 * r := by omega
  have hq₀' := hq₀
  obtain ⟨p, e, hp, he, hpe⟩ := hq₀
  have hpp : p.Prime := Nat.prime_iff.mpr hp
  have hp2 : p = 2 := by
    have h2 : 2 ∣ p ^ e := hpe ▸ hq₀even
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  subst hp2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : CharP F 2 := charP_of_card_eq_prime_pow (f := e * ∏ i, n' i)
    (by rw [hF, ← hpe, ← pow_mul])
  have hcardF : n ≤ Fintype.card F := by
    rw [hF]
    have h1 : 1 ≤ ∏ i, n' i := Finset.one_le_prod' (fun i _ => by have := hn' i; omega)
    calc n ≤ q₀ := hq₀n
      _ = q₀ ^ 1 := (pow_one _).symm
      _ ≤ q₀ ^ ∏ i, n' i := Nat.pow_le_pow_right (by omega) h1
  -- the evaluation and vanishing sets, with the distance bounds of Lemma 4.6
  have hsets : ∃ A E : Fin u → Finset F, (∀ i, (A i).card = k ∧ (E i).card = n) ∧
      (∀ i, Disjoint (A i) (E i)) ∧
      (0 < u → (((r + 1) ^ u : ℕ) : ℕ∞) ≤
          (⟨fun _ => k + r, A, E, fun _ _ => 1⟩ : AdvFTQC.Codes.PolyEvalData F (Fin u)).code.xDistance ∧
        (((r + 1) ^ u : ℕ) : ℕ∞) ≤
          (⟨fun _ => k + r, A, E, fun _ _ => 1⟩ : AdvFTQC.Codes.PolyEvalData F (Fin u)).code.zDistance) := by
    by_cases hk0 : k = 0
    · obtain ⟨E0, _, hE0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (n := n)
        (by rw [Finset.card_univ]; exact hcardF)
      refine ⟨fun _ => ∅, fun _ => E0, fun i => ⟨by simp [hk0], hE0⟩,
        fun i => Finset.disjoint_empty_left _, fun hu => ?_⟩
      apply dist_bounds u hu k n r hn2 (by omega) (fun _ => ∅) (fun _ => E0)
        (fun i => ⟨by simp [hk0], hE0⟩) (fun i => Finset.disjoint_empty_left _)
        (fun _ => ⊤) (fun _ _ _ => le_rfl) rfl (fun _ _ _ => Subfield.mem_top _)
      intro i a ha
      simp at ha
    · obtain ⟨K, hK, hKtop, A, E, hAE, hE, hA, hdisj⟩ := exists_tower (F := F) u (fun _ => k)
        (fun _ => n) (fun _ => by omega) (fun _ => hkn) q₀ hq₀' (fun _ => hq₀n) n' hn' hF
      refine ⟨A, E, hAE, hdisj, fun hu => ?_⟩
      apply dist_bounds u hu k n r hn2 (by omega) A E hAE hdisj K hK hKtop hE
      intro i a ha
      refine ⟨(hA i a ha).1, ?_⟩
      have := (hA i a ha).2
      omega
  obtain ⟨A, E, hAE, hdisj, hdist⟩ := hsets
  let D : AdvFTQC.Codes.PolyEvalData F (Fin u) := ⟨fun _ => k + r, A, E, fun _ _ => 1⟩
  have hβ : ∀ i x, D.β i x ≠ 0 := fun _ _ => one_ne_zero
  have hcE : ∀ i, Fintype.card ↥(E i) = n := fun i => by simp [(hAE i).2]
  obtain ⟨eqv, -⟩ : ∃ eqv : ∀ i, Fin n ≃ ↥(E i), True :=
    ⟨fun i => (Fintype.equivFinOfCardEq (hcE i)).symm, trivial⟩
  have hfZ : ∀ i, Module.finrank F (D.factorZ i) = k + r := fun i =>
    finrank_RS (E i) (D.β i) (hβ i) (k + r) (by rw [(hAE i).2]; omega)
  have hfXD : ∀ i, Module.finrank F (D.factorXDual i) = r := by
    intro i
    have := finrank_RSvan (E i) (A i) (D.β i) (hβ i) (k + r) (by rw [(hAE i).2]; omega)
      (by rw [(hAE i).1]; omega)
    rw [(hAE i).1] at this
    have h2 : k + r - k = r := by omega
    rw [← h2]
    exact this
  have hWZ : ∀ i, Module.finrank F
      ((dual (D.factorZ i)).map (T1 (F := F) (eqv i)).toLinearMap) = r := by
    intro i
    rw [LinearEquiv.finrank_map_eq]
    have h1 := finrank_dual (D.factorZ i)
    rw [hfZ, hcE] at h1
    have h3 : n - (k + r) = r := by omega
    exact (Nat.eq_sub_of_add_eq' h1).trans h3
  have hWX : ∀ i, Module.finrank F
      ((D.factorXDual i).map (T1 (F := F) (eqv i)).toLinearMap) = r := by
    intro i
    rw [LinearEquiv.finrank_map_eq, hfXD]
  choose HZ hHZrank hHZker hHZrow using fun i => exists_matrix n r _ (hWZ i)
  choose HX hHXrank hHXker hHXrow using fun i => exists_matrix n r _ (hWX i)
  -- the kernels
  have hkerZ : ∀ i, LinearMap.ker (HZ i).mulVecLin =
      (D.factorZ i).map (T1 (F := F) (eqv i)).toLinearMap := by
    intro i
    rw [hHZker, dual_mapT, dual_dual]
  have hkerX : ∀ i, LinearMap.ker (HX i).mulVecLin =
      (dual (D.factorXDual i)).map (T1 (F := F) (eqv i)).toLinearMap := by
    intro i
    rw [hHXker, dual_mapT]
  have hXZ : ∀ i, D.factorXDual i ≤ D.factorZ i := by
    intro i
    unfold AdvFTQC.Codes.PolyEvalData.factorXDual AdvFTQC.Codes.PolyEvalData.factorZ
      AdvFTQC.Codes.weightCode
    apply Submodule.map_mono
    apply Submodule.map_mono
    exact inf_le_left
  have hWXZ : ∀ i, (D.factorXDual i).map (T1 (F := F) (eqv i)).toLinearMap ≤
      LinearMap.ker (HZ i).mulVecLin := by
    intro i
    rw [hkerZ]
    exact Submodule.map_mono (hXZ i)
  have hfactor : ∀ i, IsHomProductFactor (HX i) (HZ i) := by
    intro i
    refine ⟨(hHXrank i).trans (Fintype.card_fin r).symm, (hHZrank i).trans (Fintype.card_fin r).symm,
      ?_⟩
    show dual (LinearMap.ker (HX i).mulVecLin) ≤ LinearMap.ker (HZ i).mulVecLin
    rw [hHXker i, dual_dual]
    exact hWXZ i
  -- `∂² = 0`
  have hZX : ∀ i, HZ i * (HX i)ᵀ = 0 := by
    intro i
    ext a b
    have hrow := hWXZ i (hHXrow i b)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hrow
    have := congrFun hrow a
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hsq : homBoundary HX HZ * homBoundary HX HZ = 0 := by
    apply singleSectorSum_sq
    intro i
    show (HX i)ᵀ * HZ i * ((HX i)ᵀ * HZ i) = 0
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (HZ i), hZX i, Matrix.zero_mul, Matrix.mul_zero]
  have hNS : (homologicalProduct HX HZ).IsNonSubsystem := by
    show dual (LinearMap.ker (homBoundary HX HZ)ᵀ.mulVecLin) ≤
      LinearMap.ker (homBoundary HX HZ).mulVecLin
    rw [← dual_range_eq, dual_dual]
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hsq, Matrix.zero_mulVec]
  -- dimensions of the factors
  have hfinZ : ∀ i, Module.finrank F (LinearMap.ker (HZ i).mulVecLin) = n - r := by
    intro i
    have h1 := LinearMap.finrank_range_add_finrank_ker (HZ i).mulVecLin
    have h2 : Module.finrank F (LinearMap.range (HZ i).mulVecLin) = r := hHZrank i
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  have hfinX : ∀ i, Module.finrank F (LinearMap.ker (HX i).mulVecLin) = n - r := by
    intro i
    have h1 := LinearMap.finrank_range_add_finrank_ker (HX i).mulVecLin
    have h2 : Module.finrank F (LinearMap.range (HX i).mulVecLin) = r := hHXrank i
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  have hlogi : ∀ i, Module.finrank F (parityCheckCode (HX i) (HZ i)).LogicalZ = k := by
    intro i
    have h1 := Submodule.finrank_quotient_add_finrank
      ((dual (parityCheckCode (HX i) (HZ i)).CX).comap (parityCheckCode (HX i) (HZ i)).CZ.subtype)
    have h2 := (Submodule.comapSubtypeEquivOfLe (hfactor i).nonSubsystem).finrank_eq
    have h3 := finrank_dual (LinearMap.ker (HX i).mulVecLin)
    have h4 := hfinZ i
    have h5 := hfinX i
    simp only [Fintype.card_fin] at h3
    change Module.finrank F (↥(LinearMap.ker (HZ i).mulVecLin) ⧸
      (dual (LinearMap.ker (HX i).mulVecLin)).comap (LinearMap.ker (HZ i).mulVecLin).subtype) = k
    change Module.finrank F (↥(LinearMap.ker (HZ i).mulVecLin) ⧸
      (dual (LinearMap.ker (HX i).mulVecLin)).comap (LinearMap.ker (HZ i).mulVecLin).subtype) +
      Module.finrank F ↥((dual (LinearMap.ker (HX i).mulVecLin)).comap
        (LinearMap.ker (HZ i).mulVecLin).subtype) =
      Module.finrank F ↥(LinearMap.ker (HZ i).mulVecLin) at h1
    change Module.finrank F ↥((dual (LinearMap.ker (HX i).mulVecLin)).comap
        (LinearMap.ker (HZ i).mulVecLin).subtype) =
      Module.finrank F ↥(dual (LinearMap.ker (HX i).mulVecLin)) at h2
    omega
  refine ⟨fun _ => r, HX, HZ, hfactor, hNS, by simp, ?_, ?_, ?_⟩
  · -- dimension
    obtain ⟨_, e3, _⟩ := AdvFTQC.HomProduct.proposition_A_3 u HX HZ hfactor
    have hsup : (homologicalProduct HX HZ).CZ ⊔ dual (homologicalProduct HX HZ).CX =
        (homologicalProduct HX HZ).CZ := sup_eq_left.mpr hNS
    unfold AdvFTQC.HomProduct.CSSCode.dimension
    rw [hsup]
    have h1 := Submodule.finrank_quotient_add_finrank
      ((dual (homologicalProduct HX HZ).CX).comap (homologicalProduct HX HZ).CZ.subtype)
    have h2 := (Submodule.comapSubtypeEquivOfLe hNS).finrank_eq
    have h3 : Module.finrank F (homologicalProduct HX HZ).LogicalZ = k ^ u := by
      rw [← e3.finrank_eq]
      let b : ∀ i, Module.Basis (Fin (Module.finrank F (parityCheckCode (HX i) (HZ i)).LogicalZ)) F
          (parityCheckCode (HX i) (HZ i)).LogicalZ := fun i => Module.finBasis F _
      rw [Module.finrank_eq_card_basis (Basis.piTensorProduct b), Fintype.card_pi]
      simp only [Fintype.card_fin, hlogi]
      simp
    change Module.finrank F (↥(homologicalProduct HX HZ).CZ ⧸
      (dual (homologicalProduct HX HZ).CX).comap (homologicalProduct HX HZ).CZ.subtype) = k ^ u at h3
    omega
  · -- distance
    rcases Nat.eq_zero_or_pos u with hu0 | hu
    · subst hu0
      simp only [pow_zero, Nat.cast_one]
      unfold AdvFTQC.HomProduct.CSSCode.distance
      exact le_min (hp_one_le_xDistance _) (hp_one_le_zDistance _)
    · obtain ⟨hdx, hdz⟩ := hdist hu
      obtain ⟨_, _, hxA4, hzA4⟩ := AdvFTQC.HomProduct.corollary_A_4 u HX HZ hfactor
      have hfam : (fun i => (⟨LinearMap.ker (HX i).mulVecLin, LinearMap.ker (HZ i).mulVecLin⟩ :
          AdvFTQC.Codes.CSSCode F (Fin n))) =
          fun i => (⟨(D.factor i).CX.map (T1 (F := F) (eqv i) : (↥(E i) → F) →ₗ[F] (Fin n → F)),
            (D.factor i).CZ.map (T1 (F := F) (eqv i) : (↥(E i) → F) →ₗ[F] (Fin n → F))⟩ :
            AdvFTQC.Codes.CSSCode F (Fin n)) := by
        funext i
        rw [hkerX i, hkerZ i]
        rfl
      have hx' : (AdvFTQC.HomProduct.CSSCode.subsystemProduct
          fun i => parityCheckCode (HX i) (HZ i)).xDistance = D.code.xDistance := by
        have := xDistance_transport (F := F) eqv D.factor
        rw [← hfam] at this
        exact this
      have hz' : (AdvFTQC.HomProduct.CSSCode.subsystemProduct
          fun i => parityCheckCode (HX i) (HZ i)).zDistance = D.code.zDistance := by
        have := zDistance_transport (F := F) eqv D.factor
        rw [← hfam] at this
        exact this
      unfold AdvFTQC.HomProduct.CSSCode.distance
      exact le_min (hdx.trans (hx' ▸ hxA4)) (hdz.trans (hz' ▸ hzA4))
  · -- stabilizer weight
    exact stabilizerWeight_le _
