-- Prove2me | solution 1 for PositivityTheory.Mix.Real.implM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:43:37.701969+00:00
-- url     : https://prove2.me/submissions/5fa9448e-6fcd-4f8a-91cf-9867c1a153ad

import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_67.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCReal
import Theorems.hex_a5.hex_ac.Thm_PositivityTheory_Mix_Real_tr_cmp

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
theorem _root_.solution (A : V ≃L[ℝ] V) (B : V → V) (h : ∀ x y, ⟪A x, B y⟫ = ⟪x, y⟫) : Impl fun w : V × V => (A w.1, B w.2) :=
  ⟨cmp A, fun _ _ _ H => tr_cmp A B h H⟩
end PositivityTheory.Mix.Real
