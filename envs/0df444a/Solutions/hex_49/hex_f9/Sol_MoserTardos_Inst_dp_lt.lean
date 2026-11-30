-- Prove2me | solution 1 for MoserTardos.Inst.dp_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:02.734066+00:00
-- url     : https://prove2.me/submissions/85266d8a-8530-46c5-9ba5-db74938d8df9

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
theorem _root_.solution {r u : ℕ} (hru : r < u) (hus : u ≤ s) (hadj : I.Adj (I.logAt T r) (I.logAt T u))
    (hu : I.Mem T s u) : I.Mem T s r ∧ I.dp T s u < I.dp T s r := by
  classical
  have hle : I.wd T s u + 1 ≤ I.wd T s r := by
    rw [I.wd_of_ne T s (show r ≠ s by omega)]
    refine le_trans ?_ (Finset.le_sup (f := fun u =>
      if I.Adj (I.logAt T r) (I.logAt T u) then I.wd T s u + 1 else ⊥) (mem_Ioc.2 ⟨hru, hus⟩))
    rw [if_pos hadj]
  rw [← I.coe_dp hu] at hle
  have h1 : ((I.dp T s u + 1 : ℕ) : WithBot ℕ) ≤ I.wd T s r := by exact_mod_cast hle
  obtain ⟨b, hb, hle'⟩ := WithBot.coe_le_iff.1 h1
  have hm : I.Mem T s r := by
    unfold Mem
    rw [hb]
    exact WithBot.coe_ne_bot
  refine ⟨hm, ?_⟩
  have h2 := I.coe_dp hm
  rw [hb] at h2
  have : I.dp T s r = b := WithBot.coe_injective h2
  have hle'' : I.dp T s u + 1 ≤ b := by exact_mod_cast hle'
  omega
end MoserTardos.Inst
