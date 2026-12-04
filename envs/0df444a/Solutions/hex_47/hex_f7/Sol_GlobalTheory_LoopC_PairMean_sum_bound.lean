-- Prove2me | solution 1 for GlobalTheory.LoopC.PairMean.sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:17.770988+00:00
-- url     : https://prove2.me/submissions/b74519a4-e245-48f6-b210-b4b5550dc164

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMass
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_17.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopCountExponentBound
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_54.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMeanStatement
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthTransversalFlagsInfIsotropicEqBotStatement
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftedFlagLatticeChainSpansStatement
import Definitions.hex_ff.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairLatticeLeLiftedPairLatticeSupIsotropicStatement
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDetStatement
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesBoundedDetLeSumStatement
import Definitions.hex_dd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlagStatement
import Definitions.hex_a3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormPosOnOrthLiftedFlagStatement
import Definitions.hex_c6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsometryUniqueOnOrthModIsotropicStatement
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPairMoveByIntegralUnipotentStatement
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSeenInDefiniteSpaceDetRankIndexStatement
import Definitions.hex_ba.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntPrimLatticeImageIsometryStatement
import Definitions.hex_26.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeSizeZ
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PairMean
namespace GlobalTheory.LoopC.PairMean
theorem _root_.solution (k : ℕ) (De N e e' l X X' : ℝ) (hDe : 1 ≤ De) (hN : 1 ≤ N) (he : 0 ≤ e) (hee : e ≤ e') (hl : 0 ≤ l)
    (hX : 0 ≤ X) (hXX : X ≤ X') :
    ∑ d ∈ Finset.Icc 1 ⌊De⌋₊, ((d : ℝ) / N) ^ k * ((d : ℝ) * N) ^ e * X * (De / d) ^ ((k : ℝ) + l + 1) ≤
      (De / N) ^ k * X' * (De ^ (4 + l) * (De * N) ^ e') := by
  have hD0 : 0 < De := by linarith
  have hN0 : 0 < N := by linarith
  have hX' : 0 ≤ X' := hX.trans hXX
  refine (Finset.sum_le_card_nsmul _ _ ((De / N) ^ k * X' * (De ^ (l + 1) * (De * N) ^ e')) fun d hd => ?_).trans ?_
  · obtain ⟨d1, d2⟩ := Finset.mem_Icc.1 hd
    have d1' : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have d2' : (d : ℝ) ≤ De := (Nat.le_floor_iff hD0.le).1 d2
    have d0 : (0 : ℝ) < d := by linarith
    have a1 : ((d : ℝ) * N) ^ e ≤ (De * N) ^ e' :=
      (Real.rpow_le_rpow (by positivity) (by gcongr) he).trans
        (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hDe hN) hee)
    have a2 : (De / d) ^ (l + 1) ≤ De ^ (l + 1) :=
      Real.rpow_le_rpow (by positivity) (div_le_self hD0.le d1') (by linarith)
    have a3 : (De / N) ^ k = ((d : ℝ) / N) ^ k * (De / d) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [add_assoc, Real.rpow_add (by positivity), Real.rpow_natCast, a3]
    calc _ = ((d : ℝ) / N) ^ k * (De / d) ^ k * X * ((De / d) ^ (l + 1) * ((d : ℝ) * N) ^ e) := by ring
      _ ≤ _ := by gcongr
  · have a1 : De * De ^ (l + 1) ≤ De ^ (4 + l) := by
      calc De * De ^ (l + 1) = De ^ (1 + (l + 1)) := by rw [Real.rpow_add hD0 1, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hDe (by linarith)
    have a2 : (⌊De⌋₊ : ℝ) ≤ De := Nat.floor_le hD0.le
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc _ ≤ De * ((De / N) ^ k * X' * (De ^ (l + 1) * (De * N) ^ e')) := by gcongr
      _ = (De / N) ^ k * X' * (De * De ^ (l + 1) * (De * N) ^ e') := by ring
      _ ≤ _ := by gcongr
end GlobalTheory.LoopC.PairMean
