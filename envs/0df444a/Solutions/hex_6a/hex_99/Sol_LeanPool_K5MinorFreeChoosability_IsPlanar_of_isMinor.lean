-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.IsPlanar.of_isMinor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:34:54.556315+00:00
-- url     : https://prove2.me/submissions/1cff8f18-dfff-4cf5-afce-66e8e6229779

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
namespace IsPlanar
theorem _root_.solution [Finite V] (hG : IsPlanar G) (h : IsMinor H G) : IsPlanar H :=
  h.elim fun M => isPlanar_of_minorModel hG M
end IsPlanar
end LeanPool.K5MinorFreeChoosability
