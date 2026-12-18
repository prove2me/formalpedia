-- Prove2me | solution 1 for Gratzer2026.cor52_numCon
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:57:22.470859+00:00
-- url     : https://prove2.me/submissions/620dfda7-8d02-4920-bcf0-47654750faa9

import Theorems.hex_1e.hex_d2.Thm_Gratzer2026_main_eq_iff
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

theorem solution {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) (h : cd L = cd S) (T : Sublattice L)
    (hST : S ≤ T) : numCon T = 2 ^ (Nat.card T - Nat.card S) * numCon S := by
  have ne : (T : Set L).Nonempty := ⟨hS.choose,hST hS.choose_spec⟩
  have eq : cd T = cd S := by
    have comp := (main_eq_iff S hS).mp h
    exact ((main_eq_iff T ne).mpr (fun x hx => comp x (fun e => hx (hST e)))).symm.trans h
  let _ : Nonempty S := hS.to_subtype
  have pos : 0 < Nat.card S := Nat.card_pos
  have le : Nat.card S ≤ Nat.card T := Nat.card_le_card_of_injective _ (Sublattice.inclusion_injective hST)
  unfold cd at eq
  rw [div_eq_div_iff (by positivity) (by positivity),
    show Nat.card T - 1 = Nat.card T - Nat.card S + (Nat.card S - 1) by omega,
    pow_add,← mul_assoc,mul_left_inj' (by positivity),mul_comm (numCon S : ℚ)] at eq
  exact_mod_cast eq
