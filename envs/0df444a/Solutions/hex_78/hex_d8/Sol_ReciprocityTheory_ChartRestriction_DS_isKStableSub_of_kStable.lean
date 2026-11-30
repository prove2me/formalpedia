-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isKStableSub_of_kStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:01.540629+00:00
-- url     : https://prove2.me/submissions/b73f9380-8a4f-4d8d-9b79-7a88e0c1efb6

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_d3.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_IteratedDerivOrbit
import Definitions.hex_99.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_InKRealSmul
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Theorems.hex_29.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_br_actM_mem_of_kStable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (S : Submodule ℂ D)
    (hS : FiniteDimensional ℂ S) (hK : ∀ k ∈ Kset ε, ∀ v ∈ S, ∃ w ∈ S, (w : H) = σ k v) :
    IsKStableSub ε E S := by
  classical
  intro a b hab v hv
  have hact : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (w : D), actM E X w = ∑ i, ∑ j, X i j • E i j w := by
    intro X w
    simp only [actM, LinearMap.sum_apply, LinearMap.smul_apply]
  have key : ∀ (c : ℂ) (p q : Fin n),
      (∑ i, ∑ j, (if i = p ∧ j = q then c else 0) • E i j v) = c • E p q v := by
    intro c p q
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    all_goals first
      | (intro x _ hx; simp [hx])
      | simp
  have hinK : ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X → X * Jm ε = Jm ε * X → inK ε X := by
    intro X h1 h2
    refine ⟨?_, h2⟩
    show Xᴴ * Jm ε + Jm ε * X = 0
    rw [h1, neg_mul, h2, neg_add_cancel]
  have hcommJ : ∀ z : ℂ, (Matrix.of fun i j => (if i = a ∧ j = b then z else 0) +
      (if i = b ∧ j = a then z else 0) : Matrix (Fin n) (Fin n) ℂ) * Jm ε =
      Jm ε * (Matrix.of fun i j => (if i = a ∧ j = b then z else 0) +
      (if i = b ∧ j = a then z else 0)) := by
    intro z
    ext i j
    simp only [Jm, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      rw [hab]
      ring
    · by_cases h2 : i = b ∧ j = a
      · obtain ⟨rfl, rfl⟩ := h2
        rw [hab]
        ring
      · rw [if_neg h1, if_neg h2]
        ring
  set X₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (if i = a ∧ j = b then (1 : ℂ) else 0) +
      (if i = b ∧ j = a then (-1 : ℂ) else 0) with hX₁
  set X₂ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (if i = a ∧ j = b then Complex.I else 0) +
      (if i = b ∧ j = a then Complex.I else 0) with hX₂
  have hJ₁ : X₁ * Jm ε = Jm ε * X₁ := by
    ext i j
    simp only [hX₁, Jm, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      rw [hab]
      ring
    · by_cases h2 : i = b ∧ j = a
      · obtain ⟨rfl, rfl⟩ := h2
        rw [hab]
        ring
      · rw [if_neg h1, if_neg h2]
        ring
  have hJ₂ : X₂ * Jm ε = Jm ε * X₂ := hcommJ Complex.I
  have hH₁ : X₁ᴴ = -X₁ := by
    ext i j
    simp only [hX₁, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply]
    have e1 : (j = a ∧ i = b) ↔ (i = b ∧ j = a) := and_comm
    have e2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
    simp only [e1, e2]
    split_ifs <;> simp [Complex.star_def, Complex.conj_I]
  have hH₂ : X₂ᴴ = -X₂ := by
    ext i j
    simp only [hX₂, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply]
    have e1 : (j = a ∧ i = b) ↔ (i = b ∧ j = a) := and_comm
    have e2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
    simp only [e1, e2]
    split_ifs <;> simp [Complex.star_def, Complex.conj_I]
  have m₁ := br_actM_mem_of_kStable hσ hD S hS hK (hinK X₁ hH₁ hJ₁) hv
  have m₂ := br_actM_mem_of_kStable hσ hD S hS hK (hinK X₂ hH₂ hJ₂) hv
  have e₁ : actM E X₁ v = E a b v + (-1 : ℂ) • E b a v := by
    rw [hact, hX₁]
    simp only [Matrix.of_apply, add_smul, Finset.sum_add_distrib]
    rw [key, key, one_smul]
  have e₂ : actM E X₂ v = Complex.I • E a b v + Complex.I • E b a v := by
    rw [hact, hX₂]
    simp only [Matrix.of_apply, add_smul, Finset.sum_add_distrib]
    rw [key, key]
  have e₃ : E a b v = (1 / 2 : ℂ) • (actM E X₁ v - Complex.I • actM E X₂ v) := by
    rw [e₁, e₂, smul_add, smul_smul, smul_smul, Complex.I_mul_I]
    module
  rw [e₃]
  exact S.smul_mem _ (S.sub_mem m₁ (S.smul_mem _ m₂))
end ReciprocityTheory.ChartRestriction.DS
