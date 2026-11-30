-- Prove2me | solution 1 for MoserTardos.Inst.mem_nbrIncl_of_mem_vbl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:58.454655+00:00
-- url     : https://prove2.me/submissions/56a54515-1794-4191-96dc-cf9f24099669

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Theorems.hex_90.hex_f8.Thm_MoserTardos_Inst_mem_nbr


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {x y : Fin n} {i : ι} (hx : i ∈ I.vbl x) (hy : i ∈ I.vbl y) :
    x ∈ I.nbrIncl y := by
  unfold nbrIncl
  by_cases h : x = y
  · exact h ▸ mem_insert_self _ _
  · exact mem_insert_of_mem (I.mem_nbr.2 ⟨h, Finset.not_disjoint_iff.2 ⟨i, hy, hx⟩⟩)
end MoserTardos.Inst
