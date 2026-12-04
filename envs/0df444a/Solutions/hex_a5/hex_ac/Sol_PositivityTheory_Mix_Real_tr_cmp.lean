-- Prove2me | solution 1 for PositivityTheory.Mix.Real.tr_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:42.623714+00:00
-- url     : https://prove2.me/submissions/3bf375e5-857e-4afd-8ab2-5ddc698fb5ed

import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_67.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCReal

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
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
namespace PositivityTheory.Mix.Real
theorem _root_.solution {β : X → X → ℝ} {β' : Y → Y → ℝ} (A : X ≃L[ℝ] Y) (B : X → Y) (h : ∀ x y, β' (A x) (B y) = β x y) {w : X × X}
    {f g : 𝓢(X, ℂ)} (H : Tr β w f g) : Tr β' (A w.1, B w.2) (cmp A f) (cmp A g) := fun y => by
  obtain ⟨x, rfl⟩ := A.surjective y
  change g (A.symm (A x)) = _ * f (A.symm (A x + A w.1))
  rw [← map_add, A.symm_apply_apply, A.symm_apply_apply, H x, h, h]
end PositivityTheory.Mix.Real
