-- Prove2me | solution 3 for GroundTheory.Global.Elliptic.cmRingEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:21:36.429478+00:00
-- url     : https://prove2.me/submissions/b76f67a2-ae6e-446c-9441-8f4e14a07de4

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
theorem solution (a : 𝓞 K) : (cmRingEquiv σ a : ℂ) = σ (algebraMap (𝓞 K) K a) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
