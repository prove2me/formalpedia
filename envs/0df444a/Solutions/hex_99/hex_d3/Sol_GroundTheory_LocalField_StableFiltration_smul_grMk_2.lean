-- Prove2me | solution 2 for GroundTheory.LocalField.StableFiltration.smul_grMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:25.47156+00:00
-- url     : https://prove2.me/submissions/ba98bacf-4a3e-49d6-b0ee-4afd52ebe1ee

import Mathlib
import Definitions.hex_03.hex_c1.Def_GroundTheory_LocalFields_FilteredSurj
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Finset Filter
open GroundTheory.LocalField.StableFiltration
variable {G V : Type*} [Group G] [CommGroup V] [MulDistribMulAction G V]
  (S : StableFiltration G V)
theorem solution {n : ℕ} (g : G) (x : S.F n) : g • S.grMk n x = S.grMk n (g • x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
