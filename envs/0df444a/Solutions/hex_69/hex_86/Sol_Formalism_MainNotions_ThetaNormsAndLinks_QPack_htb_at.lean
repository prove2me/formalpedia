-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.QPack.htb_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:10:03.808147+00:00
-- url     : https://prove2.me/submissions/32dd2d77-f093-4253-8cb2-b82ebd7e1a60

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_40.hex_3d.Thm_Formalism_MainNotions_ThetaNormsAndLinks_ospan_smul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
namespace QPack
theorem _root_.solution {D : D7} {r j p : ℕ} {Lc : ModuliIntegralCharts.Loc D r j p} {y : Lc.Pt Lc.Xm} (Q : QPack Lc y) :
    ModuliIntegralCharts.Ospan (C := (Lc.fld y).C) (Set.range (Lc.ht y)) ≤ Lc.om y ∧
    ∀ x ∈ Lc.om y, ∀ c : (Lc.fld y).C, ‖c‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) →
      c • x ∈ ModuliIntegralCharts.Ospan (C := (Lc.fld y).C) (Set.range (Lc.ht y)) := by
  have key : ∀ t : Q.TA, Q.red ⟨Q.i t, Q.i_mem t⟩ ∈ ModuliIntegralCharts.Ospan (C := (Lc.fld y).C) (Set.range (Lc.ht y)) := by
    intro t
    have ht : t ∈ Submodule.span Q.A (Set.range Q.iT) := by rw [Q.iT_span]; trivial
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      rw [← Q.ht_eq]
      exact AddSubgroup.subset_closure ⟨1, by simp, _, ⟨s, rfl⟩, by simp⟩
    | zero =>
      have : (⟨Q.i 0, Q.i_mem 0⟩ : Q.FilM) = 0 := Subtype.ext (map_zero _)
      rw [this, map_zero]; exact zero_mem _
    | add a b _ _ ha hb =>
      have : (⟨Q.i (a + b), Q.i_mem _⟩ : Q.FilM) = ⟨Q.i a, Q.i_mem a⟩ + ⟨Q.i b, Q.i_mem b⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [this, map_add]; exact add_mem ha hb
    | smul a x _ hx =>
      have : (⟨Q.i (a • x), Q.i_mem _⟩ : Q.FilM) = a • ⟨Q.i x, Q.i_mem x⟩ := Subtype.ext (map_smul _ _ _)
      rw [this, Q.red_smul]; exact ospan_smul ((Q.th_range _).2 ⟨a, rfl⟩) hx
  constructor
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨t, rfl⟩, rfl⟩
    obtain ⟨a', rfl⟩ := (Q.th_range a).1 ha
    rw [Q.ht_eq, ← Q.red_smul]
    exact (Q.red_range _).2 ⟨_, rfl⟩
  · intro x hx c hc
    obtain ⟨m, rfl⟩ := (Q.red_range x).1 hx
    obtain ⟨t, ht⟩ := Q.k_Fil m.1 m.2
    have h1 : Q.nu • m.1 = Q.i t := by
      have : Q.xi • (Q.nu • m.1 - Q.i t) = 0 := by
        rw [smul_sub, smul_smul, ← Q.ik, ht, map_smul, sub_self]
      exact sub_eq_zero.1 (Q.tf _ this)
    by_cases h0 : Q.th Q.nu = 0
    · have : c = 0 := by
        rw [← Q.th_nu, h0, norm_zero] at hc; exact norm_le_zero_iff.1 hc
      rw [this, zero_smul]; exact zero_mem _
    · have hc' : ‖c / Q.th Q.nu‖ ≤ 1 := by
        rw [norm_div]; exact div_le_one_of_le₀ (by rw [Q.th_nu]; exact hc) (norm_nonneg _)
      obtain ⟨a, ha⟩ := (Q.th_range _).1 hc'
      have e : c = Q.th (a * Q.nu) := by rw [map_mul, ha, div_mul_cancel₀ _ h0]
      rw [e, ← Q.red_smul]
      have : ((a * Q.nu) • m : Q.FilM) = ⟨Q.i (a • t), Q.i_mem _⟩ := Subtype.ext (by
        show (a * Q.nu) • m.1 = Q.i (a • t)
        rw [mul_smul, h1, map_smul])
      rw [this]; exact key _
end QPack
end Formalism.MainNotions.ThetaNormsAndLinks
