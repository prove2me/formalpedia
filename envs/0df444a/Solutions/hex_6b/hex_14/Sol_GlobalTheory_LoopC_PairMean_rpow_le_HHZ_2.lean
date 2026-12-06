-- Prove2me | solution 2 for GlobalTheory.LoopC.PairMean.rpow_le_HHZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:55.635486+00:00
-- url     : https://prove2.me/submissions/5e7d7f74-22ec-4f81-af79-990b0febf2fe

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
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_LoopC_PairMean_one_le_sizeZ
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f1.hex_81.Thm_GlobalTheory_LoopC_TermsOver_one_le_sizeZ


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
theorem _root_.solution (D : D7) (b C x : ℝ) (hb : 1 ≤ b) (hC : 1 ≤ C) (hx : x ≤ C * (D.R.m : ℝ) ^ 2 * D.R.f)
    (Z : GramM D) : b ^ x ≤ HHZ D b C Z := by
  have hm : (1 : ℝ) ≤ D.R.m := by have := D.R.two_le_m; exact_mod_cast (by omega : 1 ≤ D.R.m)
  have h1 : 1 ≤ b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f) := Real.one_le_rpow hb (by positivity)
  calc b ^ x ≤ b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f) := Real.rpow_le_rpow_of_exponent_le hb hx
    _ ≤ (b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (C * (D.R.m : ℝ)) :=
      Real.self_le_rpow_of_one_le h1 (one_le_mul_of_one_le_of_one_le hC hm)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_sizeZ D b C Z))
end GlobalTheory.LoopC.PairMean
