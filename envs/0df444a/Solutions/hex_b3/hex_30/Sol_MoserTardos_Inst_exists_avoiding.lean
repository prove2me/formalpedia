-- Prove2me | solution 1 for MoserTardos.Inst.exists_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:52:09.251238+00:00
-- url     : https://prove2.me/submissions/78b48acb-6941-4726-b18f-6a483555cf78

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Theorems.hex_35.hex_64.Thm_MoserTardos_Inst_pProb_running_le
public import Theorems.hex_49.hex_04.Thm_MoserTardos_Inst_not_ev_of_firstViolated_eq_none
public import Theorems.hex_5c.hex_8d.Thm_MoserTardos_Pseudorandom_exists_of_pProb_lt_one
public import Theorems.hex_be.hex_0d.Thm_MoserTardos_tableLaw_isPMF


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k)) :
    ∃ ω : ι → α, ∀ j, ¬ I.ev j ω := by
  set S := ∑ j, x j / (1 - x j)
  have hS : 0 ≤ S := sum_nonneg fun j _ => div_nonneg (hx0 j) (by linarith [hx1 j])
  set t := ⌊S⌋₊ + 1
  have ht : 0 < t := Nat.succ_pos _
  have htR : S < t := by
    have := Nat.lt_floor_add_one S
    push_cast [t]
    exact this
  have hlt : pProb (tableLaw P t) (fun T => ∀ s < t, (I.logAt (extend a₀ T) s).isSome) < 1 := by
    refine (I.pProb_running_le hP a₀ hx0 hx1 hlll ht).trans_lt ?_
    rw [div_lt_one (by exact_mod_cast ht)]
    exact htR
  obtain ⟨T, -, hT⟩ := _root_.Pseudorandom.exists_of_pProb_lt_one (tableLaw_isPMF hP t) hlt
  push_neg at hT
  obtain ⟨s, -, hs⟩ := hT
  refine ⟨(I.run (extend a₀ T) s).val, I.not_ev_of_firstViolated_eq_none ?_⟩
  simpa [logAt] using hs
end MoserTardos.Inst
