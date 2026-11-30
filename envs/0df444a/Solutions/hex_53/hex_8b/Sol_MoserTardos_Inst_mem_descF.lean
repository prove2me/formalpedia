-- Prove2me | solution 1 for MoserTardos.Inst.mem_descF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:15.481542+00:00
-- url     : https://prove2.me/submissions/74cd48c1-a94d-44b5-943f-dae9c05a9694

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_e3.hex_ef.Thm_MoserTardos_Inst_le_of_isDesc

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}
namespace MoserTardos.Inst
theorem _root_.solution {u r : ℕ} : u ∈ I.descF T s r ↔ I.IsDesc T s u r := by
  classical
  unfold descF
  rw [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (I.le_of_isDesc h), h⟩⟩
end MoserTardos.Inst
