-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.cast_eB_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:31:42.371875+00:00
-- url     : https://prove2.me/submissions/eca1b4b1-832b-4a79-b26e-b0ec3a79cb02

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution (hj : j + 1 ≤ r) (p : Fin (2 * r + k + 1)) :
    ∃ P : U.Ix k (j + 1) (r - (j + 1)), p = Fin.cast (by omega) (U.eB k (j + 1) (r - (j + 1)) P) := by
  obtain ⟨P, hP⟩ := (U.eB k (j + 1) (r - (j + 1))).surjective (Fin.cast (by omega) p)
  exact ⟨P, by rw [hP]; rfl⟩
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
