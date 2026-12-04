-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBN.MC.opL_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:45:49.134022+00:00
-- url     : https://prove2.me/submissions/51b51717-15cf-41bf-949f-7340dc46a383

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Theorems.hex_dd.hex_a9.Thm_Formalism_QuantumDeterminants_linear_operators_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBN.MC
theorem _root_.solution (l : Fin r) (i : Fin 6) {f g : (Fin r → ℂ) → V} (hf : f ∈ WSm r V) (hg : g ∈ WSm r V) :
    opL l i (f + g) = opL l i f + opL l i g :=
  (linear_operators_holds r V l i f g 1 hf hg).1
end Formalism.FourierDecayAlt.P.PBN.MC
