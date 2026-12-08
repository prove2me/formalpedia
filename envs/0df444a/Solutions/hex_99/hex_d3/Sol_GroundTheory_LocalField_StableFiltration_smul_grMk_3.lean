-- Prove2me | solution 3 for GroundTheory.LocalField.StableFiltration.smul_grMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:53.191595+00:00
-- url     : https://prove2.me/submissions/024ac22f-1718-4ba2-8afa-d776a5887740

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold S.grMk; first | rfl | omega | ring | norm_num | simp_all | grind)
