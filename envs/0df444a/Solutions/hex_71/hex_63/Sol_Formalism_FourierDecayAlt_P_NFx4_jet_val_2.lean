-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.jet_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:57.048812+00:00
-- url     : https://prove2.me/submissions/df4898b9-c177-44d2-ba5a-105245629893

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (A : E) : JetT U ζ0 (fun f => f ζ0 • A) :=
  ⟨Unit, inferInstance, fun _ => [], fun _ => A, fun f _ => by simp [wd]⟩
end Formalism.FourierDecayAlt.P.NFx4
