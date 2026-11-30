-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.kerPlace_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:51.262147+00:00
-- url     : https://prove2.me/submissions/a078b5ee-b89c-4dcf-ad8b-f5eb406dbe48

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_91.hex_50.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_Nj_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_e1.hex_4f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_logOm_abs
import Theorems.hex_c5.hex_40.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_phF_lower
import Theorems.hex_84.hex_a5.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_nuRow_abs
import Theorems.hex_cc.hex_11.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_log_M_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (P5 : ParameterChoice' D L) (hN : SizeN L) (hK : SizeK L) (hQD : SizeQD L) (hLa : SizeLa L)
    (hBot : SizeBot L) (hEta : SizeEta L) (hDel : SizeDel L) (w : D.what₂.Word) (j : ℕ) (hj : j ≤ D.R.m)
    (τ : D.what₂.Tau) : -(300 * szPol L ^ 7 * L.sc.b) ≤ Formalism.BasicNotions.DV.kerPlace D L w j τ := by
  set M : ℝ := 11 * szPol L ^ 5 * L.sc.b with hMdef
  have hb := one_le_b L
  have hP := one_le_szPol L
  have hM1 : 1 ≤ M := by
    have : (1:ℝ) ≤ szPol L ^ 5 := one_le_pow₀ hP
    rw [hMdef]; nlinarith
  have hnu : ∀ i ∈ Finset.range (D.R.N (j - 1)), |Formalism.BasicNotions.DV.nuRow D w j τ i| ≤ M := fun i hi =>
    nuRow_abs P5 hN hK hLa hBot hEta hDel w j hj τ i (Finset.mem_range.1 hi)
  have hOm := logOm_abs hQD hDel (L := L)
  set n := D.R.N (j - 1)
  have s1 : ∑ i ∈ Finset.range n, -(M * Real.log M + M + 1) ≤
      ∑ i ∈ Finset.range n, phF (Formalism.BasicNotions.DV.nuRow D w j τ i) :=
    Finset.sum_le_sum fun i hi => phF_lower _ M hM1 (hnu i hi)
  have s2 : |∑ i ∈ Finset.range n, Formalism.BasicNotions.DV.nuRow D w j τ i| ≤ ∑ i ∈ Finset.range n, M :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hnu)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  have s3 : (∑ i ∈ Finset.range n, Formalism.BasicNotions.DV.nuRow D w j τ i) * L.logOm ≤ n * M * (7 * szPol L) := by
    calc _ ≤ |(∑ i ∈ Finset.range n, Formalism.BasicNotions.DV.nuRow D w j τ i) * L.logOm| := le_abs_self _
      _ = |∑ i ∈ Finset.range n, Formalism.BasicNotions.DV.nuRow D w j τ i| * |L.logOm| := abs_mul _ _
      _ ≤ n * M * (7 * szPol L) := mul_le_mul s2 hOm (abs_nonneg _) (by positivity)
  have hlM := log_M_le (L := L)
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hn : (n : ℝ) ≤ szPol L := Nj_le L (j - 1) (by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hK1 : M * Real.log M + M + 1 + M * (7 * szPol L) ≤ 300 * szPol L ^ 6 * L.sc.b := by
    have e1 : M * Real.log M ≤ M * (16 * szPol L) := mul_le_mul_of_nonneg_left hlM (by linarith)
    have e2 : M ≤ M * szPol L := le_mul_of_one_le_right (by linarith) hP
    have e3 : (1:ℝ) ≤ szPol L ^ 6 * L.sc.b := by have : (1:ℝ) ≤ szPol L ^ 6 := one_le_pow₀ hP; nlinarith
    have e4 : M * szPol L = 11 * szPol L ^ 6 * L.sc.b := by rw [hMdef]; ring
    nlinarith
  have hK2 : (n : ℝ) * (M * Real.log M + M + 1 + M * (7 * szPol L)) ≤ szPol L * (300 * szPol L ^ 6 * L.sc.b) :=
    mul_le_mul hn hK1 (by positivity) (by linarith)
  have e5 : szPol L * (300 * szPol L ^ 6 * L.sc.b) = 300 * szPol L ^ 7 * L.sc.b := by ring
  unfold Formalism.BasicNotions.DV.kerPlace
  nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts
