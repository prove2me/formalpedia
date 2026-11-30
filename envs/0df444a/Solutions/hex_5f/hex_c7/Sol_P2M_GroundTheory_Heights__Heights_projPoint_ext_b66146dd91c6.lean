-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:11:56.973376+00:00
-- url     : https://prove2.me/submissions/8a229ff6-ee08-4195-b4f6-494cd484f969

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
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {x y : projectiveSpace A N}
    (h : ∀ d, ∀ f ∈ ProjSpace.grading A N d,
      f ∈ x.asHomogeneousIdeal ↔ f ∈ y.asHomogeneousIdeal) : x = y := by
  have : x.asHomogeneousIdeal = y.asHomogeneousIdeal := HomogeneousIdeal.ext' h
  cases x; cases y
  cases this
  rfl
end GroundTheory.Heights₂.Heights
