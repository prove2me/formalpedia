-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx2.PolyAt.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T15:13:57.367724+00:00
-- url     : https://prove2.me/submissions/7ac86404-7f4c-4386-8f02-0582dd44f98f

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx2
namespace PolyAt
theorem _root_.solution {N : ℕ} {φ ψ : ℂ → E} (H : PolyAt N φ) (H' : PolyAt N ψ) : PolyAt N (fun Y => φ Y + ψ Y) := by
  obtain ⟨c, hc⟩ := H
  obtain ⟨c', hc'⟩ := H'
  refine ⟨fun j => c j + c' j, fun Y => ?_⟩
  try dsimp only
  rw [hc Y, hc' Y, ← Finset.sum_add_distrib]
  simp only [smul_add]
end PolyAt
end Formalism.FourierDecayAlt.P.Qx2
