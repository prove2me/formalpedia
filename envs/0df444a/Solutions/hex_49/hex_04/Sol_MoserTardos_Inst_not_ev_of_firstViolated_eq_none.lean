-- Prove2me | solution 1 for MoserTardos.Inst.not_ev_of_firstViolated_eq_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:53:40.472053+00:00
-- url     : https://prove2.me/submissions/509420ac-d684-4d88-bf08-49f3d3dfa875

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution {ω : ι → α} (h : I.firstViolated ω = none) (j : Fin n) :
    ¬ I.ev j ω := by
  classical
  intro hj
  unfold firstViolated at h
  rw [dif_pos ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩] at h
  cases h
end MoserTardos.Inst
