-- Prove2me | solution 1 for MoserTardos.Inst.adj_of_mem_nbrIncl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:04:54.716692+00:00
-- url     : https://prove2.me/submissions/e08b1228-e551-4f10-9937-0acdaab9a579

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_04.hex_3b.Thm_MoserTardos_Inst_logAt_of_mem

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
theorem _root_.solution (hs : I.logAt T s = some j₀) {r u : ℕ} (hr : I.Mem T s r)
    (hu : I.Mem T s u) (h : I.lab T j₀ r ∈ I.nbrIncl (I.lab T j₀ u)) :
    I.Adj (I.logAt T r) (I.logAt T u) :=
  ⟨_, _, I.logAt_of_mem hs hr, I.logAt_of_mem hs hu, h⟩
end MoserTardos.Inst
