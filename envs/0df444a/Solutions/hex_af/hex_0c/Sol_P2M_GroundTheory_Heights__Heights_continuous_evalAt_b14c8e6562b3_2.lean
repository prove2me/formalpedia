-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_continuous_evalAt_b14c8e6562b3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:09.414078+00:00
-- url     : https://prove2.me/submissions/3c6e886a-d660-47e7-b251-8b6cfebca67e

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
theorem solution (ρ : A →+* ℂ) (f : MvPolynomial (Fin (N + 1)) A) :
    Continuous fun w : Fin (N + 1) → ℂ => evalAt ρ w f := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold evalAt; first | fun_prop | continuity | measurability | simp_all | aesop)
