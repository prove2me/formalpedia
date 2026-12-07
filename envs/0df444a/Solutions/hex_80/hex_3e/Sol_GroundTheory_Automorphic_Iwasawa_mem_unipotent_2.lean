-- Prove2me | solution 2 for GroundTheory.Automorphic.Iwasawa.mem_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:00.206672+00:00
-- url     : https://prove2.me/submissions/120aaee3-d738-4193-a4f5-b2e8d994b041

import Mathlib
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
  exact Iff.rfl
