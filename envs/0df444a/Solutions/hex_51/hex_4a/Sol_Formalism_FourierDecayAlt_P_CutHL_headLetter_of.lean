-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.headLetter_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:09:16.999799+00:00
-- url     : https://prove2.me/submissions/6b8117a1-6bfd-4f22-8b41-edccf0da80ab

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution (h1 : Comp1) (hPP : PlusPos) (hPZ : PlusZero) (hMP : MinusPos) (hMZ : MinusZero) :
    LevelPointCoordinates.HeadLetter := by
  intro k r j hj z z' E _ _ Dm Φ hz hz' hD hDs hR Z γ τ hZ hτ hγ hx Y
  have hH : Hyp k r j hj z z' Dm Φ Z γ τ := ⟨hz, hz', hD, hDs, hR, hZ, hτ, hγ, hx⟩
  obtain ⟨c2, c4⟩ := h1 k r j hj z z' E Dm Φ Z γ τ hH Y
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · exact ⟨hPZ k r j hj z z' E Dm Φ Z γ τ h0 hH Y, c2, hMZ k r j hj z z' E Dm Φ Z γ τ h0 hH Y, c4⟩
  · exact ⟨hPP k r j hj z z' E Dm Φ Z γ τ hpos hH Y, c2, hMP k r j hj z z' E Dm Φ Z γ τ hpos hH Y, c4⟩
end Formalism.FourierDecayAlt.P.CutHL
