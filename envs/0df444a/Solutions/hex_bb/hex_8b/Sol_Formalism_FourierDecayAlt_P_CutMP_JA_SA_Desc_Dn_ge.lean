-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.Dn_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:41.622949+00:00
-- url     : https://prove2.me/submissions/804bb949-6b50-4d50-8e96-9fae3114f4cf

import Definitions.hex_4d.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecDesc
import Definitions.hex_56.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SelfAdjointDescentHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
open Formalism.FourierDecayAlt.P.Qx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) {i : ℕ} (h : ¬ i < r) : Dn z z' i = Qx8.Dp k r z z' := by
  rw [Dn, dif_neg h]
end Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
