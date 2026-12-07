-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.sdd_cutProjK_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:41.640025+00:00
-- url     : https://prove2.me/submissions/0460d872-17c9-4382-a91b-7c9f8c101229

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_5b.hex_5d.Def_ReciprocityTheory_SemistableReduction_SemiDegDB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open NumberField
variable {K : Type} [Field K] [NumberField K] {r e : ℕ}
theorem solution (x : Fin r → K) : cutProjK K r e x = projGe K r e x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
