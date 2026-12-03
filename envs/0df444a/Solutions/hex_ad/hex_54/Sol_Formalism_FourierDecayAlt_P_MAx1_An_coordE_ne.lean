-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.coordE_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:20:15.038178+00:00
-- url     : https://prove2.me/submissions/a34aec02-3083-4074-abcd-d42d1c9a8cf0

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution {x : E r} (hx : x ∈ Qset r TT) (hTT : 0 ≤ TT) (v : M.Var r) : coordE v x ≠ 0 := by
  have hz : zE v x ≠ 0 := by
    unfold zE
    split_ifs with h
    · exact hx.1 _
    · intro h0
      have h2 : TT < Complex.normSq x.2 := hx.2
      rw [h0, Complex.normSq_zero] at h2
      linarith
  unfold coordE
  split_ifs
  · exact hz
  · simpa using hz
end Formalism.FourierDecayAlt.P.MAx1.An
