-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R.Cover.triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:34:10.56737+00:00
-- url     : https://prove2.me/submissions/dda3f99e-7960-4adc-8706-1d6152651d81

import Definitions.hex_17.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_NewtonLow
import Definitions.hex_98.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_OrderAsym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.RgJS
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R
namespace UpperTheory.ConvolutionTheory.R
namespace Cover
theorem _root_.solution {W : Type} (q : W → ℕ) : Cover 1 q q id (fun _ => 1) (fun _ => 1) :=
  ⟨fun _ => (pow_one _).symm, fun v => Or.inl ⟨by simp, fun _ _ => rfl, rfl⟩⟩
end Cover
end UpperTheory.ConvolutionTheory.R
