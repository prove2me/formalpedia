-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_isOver_projPoint_3e5b786a5baa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:52:35.715672+00:00
-- url     : https://prove2.me/submissions/d7bd89fe-d73c-4408-9336-88e342e7975c

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Theorems.hex_0b.hex_09.Thm_P2M_GroundTheory_Heights__Heights_mem_projPointOf_08f731d05651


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
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (ρ : A →+* ℂ) (v : CP N) : IsOver ρ v.rep (projPoint ρ v) :=
  fun _ _ hf => mem_projPointOf ρ _ hf
end GroundTheory.Heights₂.Heights
