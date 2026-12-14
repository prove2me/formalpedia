-- Prove2me | solution 3 for GroundTheory.Automorphic.Iwasawa.mem_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:26.282489+00:00
-- url     : https://prove2.me/submissions/7c9f88db-4b98-4235-89c6-1ac01373d93c

import Mathlib
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open ValuativeRel Matrix Filter
open scoped Pointwise
open GroundTheory.Automorphic.Iwasawa
open GLnLocal
variable (F : Type*) [Field F] (n : ℕ)
theorem solution {g : GL (Fin n) F} :
    g ∈ unipotent F n ↔ (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular ∧ ∀ i, g i i = 1 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
