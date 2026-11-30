-- Prove2me | solution 1 for GlobalTheory.LatVecPair.classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:48:27.088865+00:00
-- url     : https://prove2.me/submissions/f0bbf461-887b-4ec1-9ed3-f3b85301069e

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_e9.hex_db.Thm_GlobalTheory_LatVecPair_ideal_eq_of_inv
import Theorems.hex_d6.hex_9e.Thm_GlobalTheory_LatVecPair_exists_GL_of_equiv
import Theorems.hex_2b.hex_65.Thm_GlobalTheory_LatVecPair_exists_equiv_single
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_LatVecPair_isLattice_map
import Theorems.hex_5a.hex_e3.Thm_GlobalTheory_LatVecPair_isLattice_sum
import Theorems.hex_d2.hex_f7.Thm_GlobalTheory_LatVecPair_exists_normal
import Theorems.hex_3e.hex_c1.Thm_GlobalTheory_LatVecPair_mulVec_zero_tail
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (k : ℕ), ∀ Lf : Ideal (𝓞 E) → Submodule (𝓞 E) (Fin k → E) → Submodule (𝓞 E) (Fin (k + 1) → E), (∀ 𝔞 Λ' y, y ∈ Lf 𝔞 Λ' ↔ (∀ t ∈ 𝔞, (t : E) * y 0 ∈ (algebraMap (𝓞 E) E).range) ∧ Fin.tail y ∈ Λ') → (∀ 𝔞 Λ', 𝔞 ≠ ⊥ → Submodule.IsLattice E Λ' → Submodule.IsLattice E (Lf 𝔞 Λ') ∧ Pi.single 0 1 ∈ Lf 𝔞 Λ') ∧ (∀ Λ : Submodule (𝓞 E) (Fin (k + 1) → E), Submodule.IsLattice E Λ → ∀ x ∈ Λ, x ≠ 0 → ∃ (γ : GL (Fin (k + 1)) E) (𝔞 : Ideal (𝓞 E)) (Λ' : Submodule (𝓞 E) (Fin k → E)), 𝔞 ≠ ⊥ ∧ Submodule.IsLattice E Λ' ∧ (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) *ᵥ x = Pi.single 0 1 ∧ ∀ y, (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) *ᵥ y ∈ Lf 𝔞 Λ' ↔ y ∈ Λ) ∧ ∀ 𝔞 𝔟 Λ₁ Λ₂, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → Submodule.IsLattice E Λ₁ → Submodule.IsLattice E Λ₂ → ∀ γ : GL (Fin (k + 1)) E, (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) *ᵥ Pi.single 0 1 = Pi.single 0 1 → ((∀ y, (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) *ᵥ y ∈ Lf 𝔟 Λ₂ ↔ y ∈ Lf 𝔞 Λ₁) ↔ 𝔞 = 𝔟 ∧ (∀ y, (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E).submatrix Fin.succ Fin.succ *ᵥ y ∈ Λ₂ ↔ y ∈ Λ₁) ∧ ∀ y ∈ Λ₁, ∀ t ∈ 𝔞, (t : E) * ((fun b => (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) 0 b.succ) ⬝ᵥ y) ∈ (algebraMap (𝓞 E) E).range) := by
  intro E _ _ k Lf hLf
  refine ⟨fun 𝔞 Λ' ha hΛ' => isLattice_sum 𝔞 Λ' (Lf 𝔞 Λ') (hLf 𝔞 Λ') ha hΛ', ?_, ?_⟩
  · intro Λ hΛ x hx hx0
    obtain ⟨e₁, he₁⟩ := exists_equiv_single x hx0
    let Λ₁ := Λ.map ((e₁ : (Fin (k + 1) → E) →ₗ[E] (Fin (k + 1) → E)).restrictScalars (𝓞 E))
    have hΛ₁ : Submodule.IsLattice E Λ₁ := isLattice_map Λ hΛ _ e₁.surjective
    have hmem₁ : ∀ y, e₁ y ∈ Λ₁ ↔ y ∈ Λ := fun y => by
      constructor
      · rintro ⟨y', hy', hyy⟩
        rwa [e₁.injective hyy] at hy'
      · intro hy
        exact ⟨y, hy, rfl⟩
    have h1 : Pi.single 0 1 ∈ Λ₁ := by
      rw [← he₁]
      exact (hmem₁ x).mpr hx
    obtain ⟨e₂, 𝔞, Λ', ha, hΛ', he₂, hmem₂⟩ := exists_normal Λ₁ hΛ₁ h1
    obtain ⟨γ, hγ⟩ := exists_GL_of_equiv (e₁.trans e₂)
    refine ⟨γ, 𝔞, Λ', ha, hΛ', ?_, fun y => ?_⟩
    · rw [hγ, LinearEquiv.trans_apply, he₁, he₂]
    · rw [hγ, LinearEquiv.trans_apply, hLf, hmem₂, hmem₁]
  · intro 𝔞 𝔟 Λ₁ Λ₂ ha hb hΛ₁ hΛ₂ γ hγ
    have hm := mulVec_zero_tail (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) hγ
    set r : Fin k → E := fun b => (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) 0 b.succ with hr
    set γ' := (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E).submatrix Fin.succ Fin.succ with hγ'
    let Cd : Ideal (𝓞 E) → E → Prop := fun 𝔡 c => ∀ t ∈ 𝔡, (t : E) * c ∈ (algebraMap (𝓞 E) E).range
    have hadd : ∀ 𝔡 a b, Cd 𝔡 a → Cd 𝔡 b → Cd 𝔡 (a + b) := fun 𝔡 a b ha hb t ht => by
      rw [mul_add]
      exact Subring.add_mem _ (ha t ht) (hb t ht)
    have hneg : ∀ 𝔡 a, Cd 𝔡 a → Cd 𝔡 (-a) := fun 𝔡 a ha t ht => by
      rw [mul_neg]
      exact Subring.neg_mem _ (ha t ht)
    have hzero : ∀ 𝔡, Cd 𝔡 0 := fun 𝔡 t _ => by
      rw [mul_zero]
      exact Subring.zero_mem _
    have hv : ∀ c z, (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) *ᵥ Fin.cons c z =
        Fin.cons (c + r ⬝ᵥ z) (γ' *ᵥ z) := fun c z => by
      obtain ⟨h1, h2⟩ := hm (Fin.cons c z)
      rw [Fin.cons_zero, Fin.tail_cons] at h1
      rw [Fin.tail_cons] at h2
      rw [← Fin.cons_self_tail ((γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) *ᵥ Fin.cons c z), h1, h2]
    have hL : ∀ 𝔡 (Λ : Submodule (𝓞 E) (Fin k → E)) c z, Fin.cons c z ∈ Lf 𝔡 Λ ↔ Cd 𝔡 c ∧ z ∈ Λ := by
      intro 𝔡 Λ c z
      rw [hLf, Fin.cons_zero, Fin.tail_cons]
    have hLγ : ∀ c z, (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) E) *ᵥ Fin.cons c z ∈ Lf 𝔟 Λ₂ ↔
        Cd 𝔟 (c + r ⬝ᵥ z) ∧ γ' *ᵥ z ∈ Λ₂ := fun c z => by
      rw [hv, hL]
    constructor
    · intro H
      have H' : ∀ c z, (Cd 𝔟 (c + r ⬝ᵥ z) ∧ γ' *ᵥ z ∈ Λ₂) ↔ (Cd 𝔞 c ∧ z ∈ Λ₁) := fun c z => by
        rw [← hLγ, ← hL]
        exact H _
      have hab : 𝔞 = 𝔟 := ideal_eq_of_inv ha hb (fun c => by
        have := H' c 0
        simpa [Cd, Λ₁.zero_mem, Λ₂.zero_mem] using this)
      subst hab
      refine ⟨rfl, fun z => ?_, fun z hz t ht => ?_⟩
      · constructor
        · intro hz2
          have := (H' (-(r ⬝ᵥ z)) z).mp ⟨by rw [neg_add_cancel]; exact hzero 𝔞, hz2⟩
          exact this.2
        · intro hz1
          exact ((H' 0 z).mpr ⟨hzero 𝔞, hz1⟩).2
      · have := ((H' 0 z).mpr ⟨hzero 𝔞, hz⟩).1
        rw [zero_add] at this
        exact this t ht
    · rintro ⟨rfl, hΛ, hrow⟩ y
      rw [← Fin.cons_self_tail y, hLγ, hL]
      by_cases hy : Fin.tail y ∈ Λ₁
      · have hr' : Cd 𝔞 (r ⬝ᵥ Fin.tail y) := hrow _ hy
        constructor
        · rintro ⟨h1, -⟩
          refine ⟨?_, hy⟩
          have := hadd 𝔞 _ _ h1 (hneg 𝔞 _ hr')
          rwa [add_neg_cancel_right] at this
        · rintro ⟨h1, -⟩
          exact ⟨hadd 𝔞 _ _ h1 hr', (hΛ _).mpr hy⟩
      · constructor
        · rintro ⟨-, h2⟩
          exact absurd ((hΛ _).mp h2) hy
        · rintro ⟨-, h2⟩
          exact absurd h2 hy
end GlobalTheory.LatVecPair
