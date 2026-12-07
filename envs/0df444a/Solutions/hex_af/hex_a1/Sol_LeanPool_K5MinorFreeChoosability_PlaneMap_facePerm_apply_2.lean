-- Prove2me | solution 2 for LeanPool.K5MinorFreeChoosability.PlaneMap.facePerm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:08.579579+00:00
-- url     : https://prove2.me/submissions/bac5cb90-2035-499e-bcc6-5866fd014e02

module
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} (G : SimpleGraph V)
open LeanPool.K5MinorFreeChoosability.PlaneMap
variable {G} (M : PlaneMap G)
theorem solution (d : G.Dart) : M.facePerm d = M.rot d.symm := by 
  rfl
