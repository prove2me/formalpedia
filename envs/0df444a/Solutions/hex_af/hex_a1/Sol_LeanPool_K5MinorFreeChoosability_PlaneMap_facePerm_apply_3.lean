-- Prove2me | solution 3 for LeanPool.K5MinorFreeChoosability.PlaneMap.facePerm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:13.326479+00:00
-- url     : https://prove2.me/submissions/0d16f957-cb75-44dc-8f43-2a3e60852528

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
  | (try unfold M.facePerm; try unfold M.rot; try unfold d.symm; first | rfl | simp_all | ring | omega | grind | aesop)
