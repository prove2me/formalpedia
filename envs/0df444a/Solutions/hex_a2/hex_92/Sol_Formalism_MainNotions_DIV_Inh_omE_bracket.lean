-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.omE_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:56:58.419515+00:00
-- url     : https://prove2.me/submissions/1b9cba8a-532d-4189-b5af-9cccca439027

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Theorems.hex_bd.hex_8c.Thm_Formalism_MainNotions_DIV_Inh_low_rai
import Theorems.hex_58.hex_97.Thm_Formalism_MainNotions_DIV_Inh_low_low
import Theorems.hex_b9.hex_6d.Thm_Formalism_MainNotions_DIV_Inh_rai_rai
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
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
open MvPolynomial
variable {p q r s : ℕ}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (l l' m m' : Ln p q r s) :
    omE l l' * omE m m' - omE m m' * omE l l' =
      (if l' = m then omE l m' else 0) - (if m' = l then omE m l' else 0) := by
  have h1 := low_rai l' m
  have h2 := low_rai m' l
  have h3 := rai_rai l m
  have h4 := low_low l' m'
  set A := raiB l
  set B := lowB l'
  set C := raiB m
  set D := lowB m'
  have key : A * B * (C * D) - C * D * (A * B) =
      A * (if l' = m then 1 else 0) * D - C * (if m' = l then 1 else 0) * B := by
    have e1 : A * B * (C * D) = A * (B * C) * D := by noncomm_ring
    have e2 : C * D * (A * B) = C * (D * A) * B := by noncomm_ring
    rw [e1, e2, h1, h2]
    have e3 : ∀ d, A * (C * B + d) * D = (A * C) * (B * D) + A * d * D := by intro d; noncomm_ring
    have e4 : ∀ d, C * (A * D + d) * B = (C * A) * (D * B) + C * d * B := by intro d; noncomm_ring
    rw [e3, e4, h3, h4]; abel
  have hc : ∀ (c : ℂ) (T : Module.End ℂ (Pol p q r s)), (c • (1 : Module.End ℂ (Pol p q r s))) * T = T * (c • 1) := by
    intro c T; simp
  have hk : ∀ (P : Prop) [Decidable P] (T : Module.End ℂ (Pol p q r s)),
      (if P then (1 / 2 : ℂ) • (1 : Module.End ℂ (Pol p q r s)) else 0) * T =
        T * (if P then (1 / 2 : ℂ) • 1 else 0) := by
    intro P _ T; split_ifs
    · exact hc _ T
    · simp
  have expand : omE l l' * omE m m' - omE m m' * omE l l' = A * B * (C * D) - C * D * (A * B) := by
    simp only [omE]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hk (l = l') (C * D), hk (m = m') (A * B),
      hk (l = l') (if m = m' then (1 / 2 : ℂ) • 1 else 0)]
    abel
  rw [expand, key]
  by_cases a : l' = m <;> by_cases b : m' = l
  · subst a; subst b; simp [omE, A, B, C, D]
  · simp [a, b, omE, A, D, Ne.symm b]
  · simp [a, b, omE, C, B, Ne.symm a]
  · simp [a, b]
end Formalism.MainNotions.DIV.Inh
