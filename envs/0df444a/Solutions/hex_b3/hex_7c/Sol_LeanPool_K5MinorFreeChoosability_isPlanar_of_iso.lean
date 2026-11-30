-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.isPlanar_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:34:51.876018+00:00
-- url     : https://prove2.me/submissions/a4778aeb-b77f-4eca-b73f-62eaa0d3df79

module
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Definitions.hex_42.hex_0d.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorModel
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Theorems.hex_51.hex_72.Thm_LeanPool_K5MinorFreeChoosability_isPlanar_of_minorModel

set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] (hG : IsPlanar G) (e : H ≃g G) : IsPlanar H :=
  isPlanar_of_minorModel hG (MinorModel.ofIso e)
end LeanPool.K5MinorFreeChoosability
