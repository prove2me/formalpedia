-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.max_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:56:19.004741+00:00
-- url     : https://prove2.me/submissions/c08e2dff-0e60-47a4-99b3-df25ffdbc04d

import Definitions.hex_c1.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHRed
import Definitions.hex_d7.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdLeProdSubOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) : max 1 (x * z) ≤ max 1 x * max 1 z := by
  have h1 : (1 : ℝ) ≤ max 1 x := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 z := le_max_left _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hz (by linarith)
end Formalism.MainNotions.S.Pv.HH
