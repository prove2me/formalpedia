-- Prove2me | solution 2 for GroundTheory.LocalField.StableFiltration.coe_smul_F
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:33.4476+00:00
-- url     : https://prove2.me/submissions/2c0683fb-8ab7-411d-b15e-89d2a178ad8f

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
theorem solution {n : ℕ} (g : G) (x : S.F n) : ((g • x : S.F n) : V) = g • (x : V) := by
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
