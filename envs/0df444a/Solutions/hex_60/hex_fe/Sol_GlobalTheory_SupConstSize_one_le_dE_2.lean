-- Prove2me | solution 2 for GlobalTheory.SupConstSize.one_le_dE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:46.751982+00:00
-- url     : https://prove2.me/submissions/fc575db1-d56e-4ade-bc5b-21d9682cfecc

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_b8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSizeBoundsClassNumberVolume
import Definitions.hex_b6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogClassNumberLeLogAbsDiscrDiv
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SupConstSize
namespace GlobalTheory.SupConstSize
theorem _root_.solution (E : Type) [Field E] [NumberField E] : 1 ≤ dE E := by
  unfold dE
  have h := NumberField.discr_ne_zero E
  have : (1 : ℤ) ≤ |discr E| := Int.one_le_abs h
  have h2 : ((|discr E| : ℤ) : ℝ) = |((discr E : ℤ) : ℝ)| := Int.cast_abs
  rw [← h2]; exact_mod_cast this
end GlobalTheory.SupConstSize
