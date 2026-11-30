-- Prove2me | solution 1 for Formalism.MainNotions.S.isCutoff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:37.823706+00:00
-- url     : https://prove2.me/submissions/51b8c99f-8934-47df-b0eb-cbf27ac2ce31

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_5d.hex_38.Def_Formalism_FormalDegreeBessel_StatementRP
import Definitions.hex_74.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DataS
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
attribute [instance] LocBessel.hsN LocBessel.hsI LocBessel.hsC LocBessel.wpN LocBessel.wpI LocBessel.wpF
  LocBessel.wqN LocBessel.wqI LocBessel.wqF
namespace Formalism.MainNotions.S
theorem _root_.solution : ∃ χ : ℝ → ℝ, IsCutoff χ := by
  refine ⟨fun x => Real.smoothTransition (2 * x - 1), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro x hx
    exact Real.smoothTransition.one_of_one_le (by linarith)
end Formalism.MainNotions.S
