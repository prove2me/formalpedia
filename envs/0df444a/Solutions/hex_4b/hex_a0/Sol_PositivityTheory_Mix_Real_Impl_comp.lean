-- Prove2me | solution 1 for PositivityTheory.Mix.Real.Impl.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:23:08.992868+00:00
-- url     : https://prove2.me/submissions/27b5123f-ca0d-4f1a-9611-d565f8895a78

import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_67.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCReal
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Real
open SchwartzMap MeasureTheory FourierTransform
open scoped RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.Mix.Real
namespace Impl
theorem _root_.solution {S S' : V × V → V × V} (h : Impl S) (h' : Impl S') : Impl fun w => S (S' w) :=
  let ⟨T, hT⟩ := h
  let ⟨T', hT'⟩ := h'
  ⟨T'.trans T, fun w f g H => hT _ _ _ (hT' w f g H)⟩
end Impl
end PositivityTheory.Mix.Real
