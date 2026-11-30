-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.k33MinorFree_of_isPlanar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:37:32.105757+00:00
-- url     : https://prove2.me/submissions/1ec6a188-e318-4fe9-817a-1d73553a884f

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_dc.hex_8c.Thm_LeanPool_K5MinorFreeChoosability_not_isPlanar_K33
public import Theorems.hex_51.hex_72.Thm_LeanPool_K5MinorFreeChoosability_isPlanar_of_minorModel


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] (hG : IsPlanar G) : K33MinorFree G :=
  fun ⟨M⟩ => not_isPlanar_K33 (isPlanar_of_minorModel hG M)
end LeanPool.K5MinorFreeChoosability
