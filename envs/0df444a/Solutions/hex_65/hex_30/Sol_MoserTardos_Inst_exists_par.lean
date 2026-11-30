-- Prove2me | solution 1 for MoserTardos.Inst.exists_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:17:39.970149+00:00
-- url     : https://prove2.me/submissions/d3e55a7d-c894-457d-b938-c58ce0227ca4

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_47.hex_89.Thm_MoserTardos_Inst_exists_up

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
theorem _root_.solution {r : ℕ} (hr : I.Mem T s r) (hrs : r ≠ s) : ∃ u, I.par T s r = some u := by
  classical
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := I.exists_up hr hrs
  unfold par
  rw [dif_pos ⟨u, h1, h2, h3, h4, hr, h5⟩]
  exact ⟨_, rfl⟩
end MoserTardos.Inst
