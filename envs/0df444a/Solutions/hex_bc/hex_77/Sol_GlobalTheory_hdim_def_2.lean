-- Prove2me | solution 2 for GlobalTheory.hdim_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:54.668668+00:00
-- url     : https://prove2.me/submissions/28a03c74-00cf-4a52-9594-f5bc7a3bc87d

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
  rfl
