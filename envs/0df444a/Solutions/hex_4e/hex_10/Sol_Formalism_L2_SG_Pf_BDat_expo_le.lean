-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BDat.expo_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:24:28.779375+00:00
-- url     : https://prove2.me/submissions/fcd2717a-7e2e-4a1d-9da0-e2822dd3b8cb

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_39.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesSh
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open scoped ENNReal
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDat
open scoped Classical
open Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.BDat
theorem _root_.solution (L f m Ca Cn Cb Cβ : ℝ) (hL : 0 ≤ L) (hf : 0 ≤ f) (hm : 1 ≤ m) (hβ : 0 ≤ Cβ) :
    Ca * m ^ 2 * f * L + Cb * m ^ 5 * f * (Cβ * L) + Cn * m ^ 2 * f * L ≤
      (max 0 Cb * Cβ + |Ca| + |Cn|) * m ^ 5 * f * L := by
  have hP : 0 ≤ f * L := mul_nonneg hf hL
  have hm2 : m ^ 2 ≤ m ^ 5 := pow_le_pow_right₀ hm (by norm_num)
  have hm5 : 0 ≤ m ^ 5 := by positivity
  have hm2' : 0 ≤ m ^ 2 := by positivity
  have h1 : Ca * m ^ 2 ≤ |Ca| * m ^ 5 :=
    (mul_le_mul_of_nonneg_right (le_abs_self Ca) hm2').trans (mul_le_mul_of_nonneg_left hm2 (abs_nonneg _))
  have h2 : Cn * m ^ 2 ≤ |Cn| * m ^ 5 :=
    (mul_le_mul_of_nonneg_right (le_abs_self Cn) hm2').trans (mul_le_mul_of_nonneg_left hm2 (abs_nonneg _))
  have h3 : Cb * Cβ * m ^ 5 ≤ max 0 Cb * Cβ * m ^ 5 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 Cb) hβ) hm5
  have h4 : Ca * m ^ 2 + Cb * Cβ * m ^ 5 + Cn * m ^ 2 ≤ (max 0 Cb * Cβ + |Ca| + |Cn|) * m ^ 5 := by
    nlinarith [h1, h2, h3]
  calc Ca * m ^ 2 * f * L + Cb * m ^ 5 * f * (Cβ * L) + Cn * m ^ 2 * f * L
      = (Ca * m ^ 2 + Cb * Cβ * m ^ 5 + Cn * m ^ 2) * (f * L) := by ring
    _ ≤ ((max 0 Cb * Cβ + |Ca| + |Cn|) * m ^ 5) * (f * L) := mul_le_mul_of_nonneg_right h4 hP
    _ = (max 0 Cb * Cβ + |Ca| + |Cn|) * m ^ 5 * f * L := by ring
end Formalism.L2.SG.Pf.BDat
