-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.poly_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:40.482701+00:00
-- url     : https://prove2.me/submissions/b809c038-2266-476a-9951-bf9591d5cc1f

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {de ε be : ℝ} (hε : 0 ≤ ε) (hde : 40 * ε ≤ de) (hde6 : de < 1 / 6) (hbe : be ≤ de / 2 - 18 * ε) :
    (1 - 2 * de) * (1 + be) * (1 + de) ≤ 1 - ε := by
  have hde0 : 0 ≤ de := by linarith
  have hu : 0 ≤ (1 - 2 * de) * (1 + de) := mul_nonneg (by linarith) (by linarith)
  have h1 : (1 + be) * ((1 - 2 * de) * (1 + de)) ≤ (1 + de / 2 - 18 * ε) * ((1 - 2 * de) * (1 + de)) :=
    mul_le_mul_of_nonneg_right (by linarith) hu
  have h2 : (1 + de / 2 - 18 * ε) * ((1 - 2 * de) * (1 + de)) ≤ (1 + de / 2) * ((1 - 2 * de) * (1 + de)) :=
    mul_le_mul_of_nonneg_right (by linarith) hu
  have h3 : (1 + de / 2) * ((1 - 2 * de) * (1 + de)) = 1 - de / 2 - 5 / 2 * de ^ 2 - de ^ 3 := by ring
  have h4 : 0 ≤ de ^ 2 := by positivity
  have h5 : 0 ≤ de ^ 3 := by positivity
  calc (1 - 2 * de) * (1 + be) * (1 + de) = (1 + be) * ((1 - 2 * de) * (1 + de)) := by ring
    _ ≤ 1 - de / 2 - 5 / 2 * de ^ 2 - de ^ 3 := by linarith
    _ ≤ 1 - ε := by linarith
end Formalism.MainNotions.ColumnSystems.Pf
