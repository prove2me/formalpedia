-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.LT_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:56.000122+00:00
-- url     : https://prove2.me/submissions/3e4e941f-a7a3-4674-ae27-aeac38beb7bd

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution {r : ℕ} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hL : L ∈ C2.LTset (r + 1)) :
    L.submatrix Fin.castSucc Fin.castSucc ∈ C2.LTset r :=
  ⟨fun i j h => hL.1 _ _ (Fin.castSucc_lt_castSucc_iff.2 h), fun i => hL.2 _⟩
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
