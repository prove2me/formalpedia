-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_evalAt_conj_0a36b689fa81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:11:50.21478+00:00
-- url     : https://prove2.me/submissions/53dc558b-b1e9-4734-aca7-512f136da15a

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
theorem _root_.solution (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (f : MvPolynomial (Fin (N + 1)) A) :
    evalAt ((starRingEnd ℂ).comp ρ) (CP.conjVec w) f = starRingEnd ℂ (evalAt ρ w f) := by
  rw [evalAt, evalAt, eval₂_comp_left]
  rfl
end GroundTheory.Heights₂.Heights
