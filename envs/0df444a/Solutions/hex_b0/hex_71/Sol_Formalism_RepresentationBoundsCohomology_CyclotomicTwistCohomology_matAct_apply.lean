-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.matAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:40:35.443143+00:00
-- url     : https://prove2.me/submissions/14f7c85c-2281-4429-a005-52f8a3c0153f

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] {r : ℕ}
    (V : Matrix (Fin r) (Fin r) R) (g0 : X →ₗ[R] X) (v : Fin r → X) :
    matAct V g0 v = fun k => ∑ t, V k t • g0 (v t) := by
  funext k
  simp [matAct, LinearMap.pi_apply, LinearMap.sum_apply]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
