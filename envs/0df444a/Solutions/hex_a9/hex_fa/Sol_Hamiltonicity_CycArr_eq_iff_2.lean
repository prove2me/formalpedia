-- Prove2me | solution 2 for Hamiltonicity.CycArr.eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T21:47:09.700454+00:00
-- url     : https://prove2.me/submissions/9c49b807-4ff6-44f9-beb5-1b67e6b0845a

module
public import Definitions.hex_55.hex_1b.Def_MengerHamilton_Menger
public import Definitions.hex_e6.hex_47.Def_MengerHamilton_CyclicArrangement
public import Theorems.hex_ff.hex_5c.Thm_Hamiltonicity_CycArr_pos
public import Theorems.hex_c4.hex_1e.Thm_Hamiltonicity_CycArr_eq_mod

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open Hamiltonicity
variable {V : Type*}
open Hamiltonicity.CycArr
variable {G : SimpleGraph V} {m : ℕ} {f : ℕ → V}
namespace Hamiltonicity.CycArr
theorem _root_.solution (h : CycArr G m f) {i j : ℕ} : f i = f j ↔ i % m = j % m := by
  constructor
  · intro hij
    rw [h.eq_mod i, h.eq_mod j] at hij
    exact h.inj _ _ (Nat.mod_lt _ h.pos) (Nat.mod_lt _ h.pos) hij
  · intro hij
    rw [h.eq_mod i, h.eq_mod j, hij]
end Hamiltonicity.CycArr
