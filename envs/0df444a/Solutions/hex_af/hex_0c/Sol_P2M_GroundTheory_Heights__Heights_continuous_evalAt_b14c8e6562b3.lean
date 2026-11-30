-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_continuous_evalAt_b14c8e6562b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:42:36.610971+00:00
-- url     : https://prove2.me/submissions/684ef1fb-afbe-4445-8d34-8dea8d613c29

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
variable {A : Type*} [CommRing A]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (ρ : A →+* ℂ) (f : MvPolynomial (Fin (N + 1)) A) :
    Continuous fun w : Fin (N + 1) → ℂ => evalAt ρ w f := by
  have : (fun w : Fin (N + 1) → ℂ => evalAt ρ w f) = fun w => eval w (map ρ f) := by
    funext w; rw [eval_map]
  rw [this]
  exact MvPolynomial.continuous_eval _
end GroundTheory.Heights₂.Heights
