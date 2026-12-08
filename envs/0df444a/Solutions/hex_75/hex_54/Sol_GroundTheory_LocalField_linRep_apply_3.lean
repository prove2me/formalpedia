-- Prove2me | solution 3 for GroundTheory.LocalField.linRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:33:55.50188+00:00
-- url     : https://prove2.me/submissions/9c837d51-8565-4907-a8b1-d990ff7a89f2

import Mathlib
import Definitions.hex_2a.hex_c3.Def_GroundTheory_LocalFields_BrauerInductionCharacters
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_6d.hex_66.Def_GroundTheory_LocalFields_BrauerInductionClifford
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Module Representation
variable {G : Type*} [Group G]
theorem solution (l : G →* ℂˣ) (g : G) (z : ℂ) : linRep l g z = (l g : ℂ) * z := by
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
