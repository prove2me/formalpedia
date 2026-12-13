-- Prove2me | solution 3 for GlobalTheory.hdim_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:50:50.239839+00:00
-- url     : https://prove2.me/submissions/3023fa26-6391-4459-a1fc-54bc23ae2def

import Mathlib
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ToAbSheafPreservesFiniteLimits
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}}
variable (k : Type v) [Field k] [Algebra k Γ(X, ⊤)] {F G : X.Modules} (n : ℕ)
theorem solution (F : X.Modules) : hdim k F n = Module.finrank k (coh F n) := by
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
  | (try unfold Module.finrank; try unfold coh; first | rfl | simp_all | ring | omega | grind | aesop)
