-- Prove2me | solution 1 for MoserTardos.Inst.exists_up
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:08.967672+00:00
-- url     : https://prove2.me/submissions/4256f6b0-d266-4345-8bc3-5267c2520035

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_db.hex_53.Thm_MoserTardos_Inst_wd_of_ne
public import Theorems.hex_d0.hex_42.Thm_MoserTardos_Inst_coe_dp

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
namespace MoserTardos.Inst
theorem _root_.solution {r : ℕ} (hr : I.Mem T s r) (hrs : r ≠ s) :
    ∃ u, r < u ∧ u ≤ s ∧ I.Adj (I.logAt T r) (I.logAt T u) ∧ I.Mem T s u ∧
      I.dp T s r = I.dp T s u + 1 := by
  classical
  have h := I.wd_of_ne T s hrs
  have hne : (Ioc r s).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    rw [h', sup_empty] at h
    exact hr h
  obtain ⟨u, hu, hsup⟩ := exists_mem_eq_sup (Ioc r s) hne fun u =>
    if I.Adj (I.logAt T r) (I.logAt T u) then I.wd T s u + 1 else ⊥
  rw [hsup] at h
  by_cases hadj : I.Adj (I.logAt T r) (I.logAt T u)
  · rw [if_pos hadj] at h
    have hum : I.Mem T s u := by
      intro hb
      rw [hb, WithBot.bot_add] at h
      exact hr h
    refine ⟨u, (mem_Ioc.1 hu).1, (mem_Ioc.1 hu).2, hadj, hum, ?_⟩
    rw [← I.coe_dp hum, ← I.coe_dp hr] at h
    exact_mod_cast h
  · rw [if_neg hadj] at h
    exact absurd h hr
end MoserTardos.Inst
