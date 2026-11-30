-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.frame_at_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:21:38.52118+00:00
-- url     : https://prove2.me/submissions/5bd6dd04-1b0b-4f1b-a096-58206bcf8bb1

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_61.hex_5f.Thm_Formalism_MainNotions_Lnk_rank_eq_card
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e9.hex_9b.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_joint_a_ramified_holds
import Theorems.hex_90.hex_0b.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_word_count_bound_holds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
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
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {D : D7} (L : SizeData₂ D) (C0 CH sg de eB : ℝ) (hsgx : sg = L.sc.x ^ (-CH)) (hsg20 : sg ≤ 1 / 20)
    (hde0 : 0 ≤ de) (hde4 : de ≤ 1 / 4) (hC0 : 1 ≤ C0)
    (hR : FrameReal_at D sg de eB) (hP : ChProviso_at L C0) (hCo : ChCode_at L C0 CH) (hFull : D.NuFull)
    (hLat : Lat_at D) : Frame_at D (5 * sg + 3 * Real.sqrt de) eB := by
  obtain ⟨κ₁, i1, i2, v, Y, Y', Ball, γ, ιf, i3, i4, Bf, Vr, η0, η1, e0, hG, hγ, hBV, hV, hcard, h0, h0', h1, he0,
    hse, heB, hcor, hS⟩ := hR
  have hx0 : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have hsg0 : 0 < sg := by rw [hsgx]; exact Real.rpow_pos_of_pos hx0 _
  have hD0 : 0 < D.what₂.Dstar := by rw [← D.Dstar_eq D.u₀]; exact (D.mem D.u₀).A.Dstar_pos
  have hG2 : 0 < GamL L ^ 2 := pow_pos (Real.exp_pos _) 2
  refine ⟨5 * sg + 3 * Real.sqrt de, 2 * e0, by positivity, le_refl _, by linarith, heB, fun HH hHH hpos => ?_⟩
  have hRs : D.what₂.Dstar / sg ≤ RsG ιf := by
    refine word_count_bound_holds D.what₂.Word ιf D.what₂.Dstar sg C0 (GamL L) hD0 hsg0 (by linarith) (Real.exp_pos _) ?_ ?_
    · have h := hCo
      unfold ChCode_at at h
      rw [hsgx, Real.rpow_neg hx0.le, div_inv_eq_mul]
      exact h
    · intro u
      have h := (hP u).1
      rw [le_div_iff₀ hD0] at h
      rw [hcard u]
      calc D.what₂.Dstar * (GamL L ^ 2)⁻¹ / C0 = (C0⁻¹ * D.what₂.Dstar) * (GamL L ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]; ring
        _ ≤ ((D.duS u : ℝ) * GamL L ^ 2) * (GamL L ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hG2.le)
        _ = (D.duS u : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hG2.ne', mul_one]
  have hc : ∀ u, (Fintype.card (D.div.Nu u).ι : ℝ) = ((D.div.Nu u).rank : ℝ) := fun u => by
    rw [rank_eq_card (D.div.Nu u) (hFull u).2]
  have hdpos : ∀ u, (0 : ℝ) < ((D.div.Nu u).rank : ℝ) := fun u => Nat.cast_pos.mpr (hLat.1 u).1
  have hRpos : (0 : ℝ) < ∑ u, ((D.div.Nu u).rank : ℝ) :=
    Finset.sum_pos (fun u _ => hdpos u) Finset.univ_nonempty
  have hs : sFrame D.div.Nu D.div.h * (∑ u, ((D.div.Nu u).rank : ℝ)) =
      ∑ u, ((D.div.Nu u).rank : ℝ) * ((D.div.Nu u).mu - D.div.h u) := by
    unfold sFrame Rsum dU
    rw [Nat.cast_sum, div_mul_cancel₀ _ hRpos.ne']
  have hsup : ∀ u, (D.div.Nu u).muMax - D.div.h u ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u => (D.div.Nu u).muMax - D.div.h u) := fun u =>
    Finset.le_sup' (fun u => (D.div.Nu u).muMax - D.div.h u) (Finset.mem_univ u)
  have hsle : sFrame D.div.Nu D.div.h ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u => (D.div.Nu u).muMax - D.div.h u) := by
    have h2 : ∑ u, ((D.div.Nu u).rank : ℝ) * ((D.div.Nu u).mu - D.div.h u) ≤
        ∑ u, ((D.div.Nu u).rank : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun u => (D.div.Nu u).muMax - D.div.h u) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
        (le_trans (by have := (hLat.1 u).2; linarith) (hsup u)) (hdpos u).le)
    rw [← hs, ← Finset.sum_mul, mul_comm] at h2
    exact le_of_mul_le_mul_left h2 hRpos
  have hNum : LatNum D.div.RR.dualB D.div.RR.dualX D.div.RR.dualL (fun u => (D.div.Nu u).b)
      (fun u => (D.div.Nu u).X) (fun u => (D.div.Nu u).L) D.div.h (sFrame D.div.Nu D.div.h)
      (uFrame D.div.Nu D.div.h) HH := by
    refine ⟨?_, ?_, ?_, hHH, hpos.le⟩
    · simp only [hc]
      exact le_of_eq hs
    · unfold uFrame; linarith
    · intro u
      have := hsup u
      unfold uFrame
      show (D.div.Nu u).muMax - D.div.h u ≤ _
      linarith
  exact joint_a_ramified_holds D.what₂.LL (Module.Dual D.what₂.LL D.div.RR.V) D.div.RR.ι κ₁ D.what₂.Word
    (fun u => (D.div.Nu u).V) (fun u => (D.div.Nu u).ι) D.div.RR.dualB D.div.RR.dualX D.div.RR.dualL
    (fun u => (D.div.Nu u).b) (fun u => (D.div.Nu u).X) (fun u => (D.div.Nu u).L) D.div.Bk D.div.h v Y Y' Ball γ ιf Bf Vr
    _ _ HH D.what₂.delp D.what₂.Dstar sg η0 η1 e0 de hG hNum hγ hBV hV hD0 hsg0 hsg20 hRs h0 h0' h1 he0 hse hde0 hde4
    hcor hS
end Formalism.MainNotions.Lnk
