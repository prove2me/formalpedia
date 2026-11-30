-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.gbar_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:23:43.45308+00:00
-- url     : https://prove2.me/submissions/6178e90f-fa27-4a7c-b72f-0c8e5994bbe3

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Theorems.hex_66.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_col_apply
import Theorems.hex_f2.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_supW
import Theorems.hex_36.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_offW
import Theorems.hex_7f.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_cc
import Theorems.hex_77.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_add
import Theorems.hex_49.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mulVec_cc
import Theorems.hex_fc.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_bvec_supW
import Theorems.hex_0c.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_not_isW_eI
import Theorems.hex_97.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_gbar_mem_GV
import Theorems.hex_64.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_bvec_offW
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
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
variable (hG : IsClosedSubgroup (GV k r)) (hEG : embWb k r γ ∈ GV k r)
include hG hEG
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
theorem _root_.solution (g : Mat k r) (hg : g ∈ Nset k r) : gbar k r γ g ∈ Nset k r := by
  have hE := hG.unit _ hEG
  simp only [Nset, Set.mem_setOf_eq] at hg ⊢
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have key1 : ∀ (a : Fin r) (i : Fin (2 * r + k + 1)), a.val ≤ i.val →
      (g *ᵥ bvec (eI k r a)) i = bvec (eI k r a) i := by
    intro a i hai
    rw [col_apply, hg2 a i hai]
    simp [bvec, Pi.single_apply]
  have key2 : ∀ y : Fin (2 * r + k + 1) → ℂ, (∀ l, ¬ isW k r l → y l = 0) →
      ∀ i : Fin (2 * r + k + 1), r ≤ i.val → (g *ᵥ y) i = y i := by
    intro y hy i hi
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · by_cases hiW : isW k r i
      · obtain ⟨h1, h2⟩ : r ≤ i.val ∧ i.val ≤ r + k := hiW
        rw [hg3 i i h1 h2 hi, if_pos rfl, one_mul]
      · rw [hy i hiW, mul_zero]
    · intro l _ hli
      by_cases hl : isW k r l
      · obtain ⟨h1, h2⟩ : r ≤ l.val ∧ l.val ≤ r + k := hl
        rw [hg3 i l h1 h2 hi, if_neg (Ne.symm hli), zero_mul]
      · rw [hy l hl, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨gbar_mem_GV hG hEG g hg1, ?_, ?_⟩
  · intro a i hai
    rw [show gbar k r γ g i (eI k r a) = (gbar k r γ g *ᵥ bvec (eI k r a)) i from (col_apply _ _ _).symm]
    rw [← cc_bvec_offW hG hEG (eI k r a) (not_isW_eI a), gbar_mulVec_cc hE]
    have hd : ∀ l, isW k r l → (g *ᵥ bvec (eI k r a) - bvec (eI k r a)) l = 0 := by
      intro l hl
      obtain ⟨h1, _⟩ : r ≤ l.val ∧ l.val ≤ r + k := hl
      rw [Pi.sub_apply, key1 a l (by have := a.isLt; omega), sub_self]
    have hc : g *ᵥ bvec (eI k r a) = bvec (eI k r a) + (g *ᵥ bvec (eI k r a) - bvec (eI k r a)) := by
      abel
    rw [hc, cc_add hE, cc_bvec_offW hG hEG (eI k r a) (not_isW_eI a), cc_offW hE _ hd]
    simp only [Pi.add_apply, Pi.sub_apply, key1 a i hai, sub_self, map_zero, add_zero]
    simp [bvec, Pi.single_apply]
  · intro i j hj1 hj2 hi
    have hjW : isW k r j := show r ≤ j.val ∧ j.val ≤ r + k from ⟨hj1, hj2⟩
    rw [show gbar k r γ g i j = (gbar k r γ g *ᵥ bvec j) i from (col_apply _ _ _).symm]
    rw [← cc_cc hE (bvec j), gbar_mulVec_cc hE]
    have hy : ∀ l, ¬ isW k r l → cc γ (bvec j) l = 0 := cc_supW hE _ (bvec_supW j hjW)
    have hd : ∀ l, isW k r l → (g *ᵥ cc γ (bvec j) - cc γ (bvec j)) l = 0 := by
      intro l hl
      obtain ⟨h1, _⟩ : r ≤ l.val ∧ l.val ≤ r + k := hl
      rw [Pi.sub_apply, key2 _ hy l h1, sub_self]
    have hc : g *ᵥ cc γ (bvec j) = cc γ (bvec j) + (g *ᵥ cc γ (bvec j) - cc γ (bvec j)) := by
      abel
    rw [hc, cc_add hE, cc_cc hE, cc_offW hE _ hd]
    simp only [Pi.add_apply, Pi.sub_apply, key2 _ hy i hi, sub_self, map_zero, add_zero]
    simp [bvec, Pi.single_apply]
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
