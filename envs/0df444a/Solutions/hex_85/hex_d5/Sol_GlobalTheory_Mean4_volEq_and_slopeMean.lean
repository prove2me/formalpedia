-- Prove2me | solution 1 for GlobalTheory.Mean4.volEq_and_slopeMean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:16:05.930319+00:00
-- url     : https://prove2.me/submissions/f61c66b7-7f7e-4680-bda7-491b8a5c81fe

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_69.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfSlopesMean
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLimitAtZeroStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMean
import Theorems.hex_85.hex_96.Thm_GlobalTheory_Mean4_two_le_weight_threshold
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bc.hex_77.Thm_GlobalTheory_SlopeCompare_flagDeg_pos
import Theorems.hex_12.hex_ba.Thm_GlobalTheory_T_self_intersection_limit_at_zero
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), ∀ (Φ : ℝ → Fn Y) (C : ℝ),
    2 < D.R.f * (Y.N - 1) → LimFam Φ → PolySize A Φ → Agree A → Degrees A → EqVol A → Propor Y → Lower Φ C →
    GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.VolEq Y ∧ GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.SlopeMean Y C := by
  intro D Y A Φ C hf hLim hPoly hAg hDeg hEq hProp hLow
  obtain ⟨hw, hvol, -, hgeo⟩ := hDeg
  have hrat : ∀ u : D.what₂.Tau → Fin Y.N → ℚ, IsRat Y (GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.realWt Y u) :=
    fun u τ i => ⟨u τ i, rfl⟩
  refine ⟨⟨A.w, ⟨hw, hvol, fun u g hu c => ?_⟩, hEq⟩, fun u g hu => ?_⟩
  · convert hgeo _ (two_le_weight_threshold Y hf hu) _ (hrat u) c
  set v := GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.realWt Y u with hv
  have hB := two_le_weight_threshold Y hf hu
  set B := bigB0 Y v g with hBdef
  have hfd : 0 < flagDeg D.what₂.Tau Y.N v := GlobalTheory.SlopeCompare.flagDeg_pos hu.2.1
  obtain ⟨c₀⟩ := Y.compNe
  have hn : (0 : ℝ) < Fintype.card Y.Comp := by exact_mod_cast Fintype.card_pos
  have hvol' : Y.vol = Fintype.card Y.Comp * A.w c₀ := by
    rw [hvol, Finset.sum_congr rfl fun c _ => hEq c c₀]
    simp
  have hg : geoDeg Y v = Fintype.card Y.Comp * A.w c₀ * flagDeg D.what₂.Tau Y.N v := by
    rw [geoDeg, hProp, hvol']; rfl
  have hw₀ := hw c₀
  have hgpos : 0 < geoDeg Y v := by rw [hg]; positivity
  have hd : (0 : ℝ) < (dimY Y : ℝ) + 1 := by positivity
  obtain ⟨_, hP⟩ := hPoly
  have hsum := (hP B hB).2 v
  have hmean : GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.compMean Y
      (fun c => evS Y (A.Ps B c) v 0 / (((dimY Y : ℝ) + 1) * (A.w c₀ * flagDeg D.what₂.Tau Y.N v))) =
      atWt Y (Φ B) v / (((dimY Y : ℝ) + 1) * geoDeg Y v) := by
    rw [GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.compMean, ← Finset.sum_div, hsum, hg]
    field_simp
  refine ⟨_, fun c => ?_, ⟨Φ B, hLim B hB, hgpos, hmean⟩, ?_⟩
  · have h1 := GlobalTheory.T.self_intersection_limit_at_zero D Y A hAg B hB v (hrat u) hu.2.1 c
    have h2 := hgeo B hB v (hrat u) c
    rw [hEq c c₀] at h2
    exact h1.div (h2.const_mul _) (by positivity)
  · rw [hmean, le_div_iff₀ (by positivity)]
    have h := hLow v g hu
    refine le_trans (le_of_eq ?_) h
    rw [GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.errTerm, lg]
    ring
end GlobalTheory.Mean4
