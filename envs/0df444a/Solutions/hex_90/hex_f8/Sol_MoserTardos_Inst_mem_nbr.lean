-- Prove2me | solution 1 for MoserTardos.Inst.mem_nbr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:32:27.266061+00:00
-- url     : https://prove2.me/submissions/c425f5c0-9693-4cc4-838f-3e62df74816f

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {j k : Fin n} : k ∈ I.nbr j ↔ k ≠ j ∧ ¬ Disjoint (I.vbl j) (I.vbl k) := by
  classical
  unfold nbr
  simp
end MoserTardos.Inst
