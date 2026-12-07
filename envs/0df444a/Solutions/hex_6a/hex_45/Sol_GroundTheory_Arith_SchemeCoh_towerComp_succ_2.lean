-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.towerComp_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:25.074904+00:00
-- url     : https://prove2.me/submissions/4e6fe256-ca68-4179-af68-d803e02275b6

import Mathlib
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {A : Type u} [CommRing A] {E : ℕ → Type u} [∀ n, AddCommGroup (E n)]
  [∀ n, Module A (E n)] (τ : ∀ n, E (n + 1) →ₗ[A] E n)
theorem solution (n k : ℕ) : towerComp τ n (k + 1) = (towerComp τ n k).comp (τ (n + k)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
