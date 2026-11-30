-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.WeightedSlopeBounds.exponent_le_upper
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T04:38:04.774797+00:00
-- url     : https://prove2.me/submissions/29ffb5d9-c8ed-4ac6-bc95-ee01e6e66100

import Definitions.hex_2f.hex_d5.Def_Formalism_SizeWindowBrackets_QuotientSlopeBoundsWith
import Definitions.hex_1f.hex_dd.Def_Formalism_RankGapBounds_RankGapProofs_WeightedMeanData
import Definitions.hex_d0.hex_bd.Def_Formalism_RankGapBounds_RankGapProofs_UniformMeanTopLine
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.WeightedSlopeBounds
open Formalism.RankGapBounds.WeightedMeanData
noncomputable section
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)]
  [∀ u0, Nonempty (W u0)] {Top : Type} [Fintype Top] {m f : ℕ}
variable (D : Data U0 W Top m f) (C : Consts) (Xpp : ℝ)
namespace Formalism.LFunctionChainParameters.WeightedSlopeBounds
theorem _root_.solution (hE : EComp5 D C) (u0 : U0) (u : W u0) :
    D.Ee u0 u ≤ (m : ℝ) * (D.sumA * D.lg + C.cE * D.B0) := by
  have := (abs_le.mp (hE u0 u)).2
  linarith
end Formalism.LFunctionChainParameters.WeightedSlopeBounds
