-- Prove2me | solution 1 for SinkhornTropicalCore.karp_contracted_cycle_strict_increase
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:09:03.157553+00:00
-- url     : https://prove2.me/submissions/9c021d47-8e03-482d-94c6-220728cbc40b

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z
import Theorems.hex_f6.hex_f9.Thm_SinkhornTropicalCore_list_sum_ge_len_mul

open SinkhornTropicalCore

theorem solution (μ : Int) :
    ∀ (ws : List Int),
      (∀ w ∈ ws, μ ≤ w) → (∃ w ∈ ws, μ < w) →
      (ws.length : Int) * μ < ws.sum
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | w :: rest, hall, hex => by
    have hw : μ ≤ w := hall w (List.mem_cons_self ..)
    have hrest_le : (rest.length : Int) * μ ≤ rest.sum :=
      list_sum_ge_len_mul μ rest (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    rcases hex with ⟨w0, hmem, hlt⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · simp only [List.length_cons, List.sum_cons]
      have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      omega
    · have ih := solution μ rest
        (fun y hy => hall y (List.mem_cons_of_mem _ hy)) ⟨w0, hmem_rest, hlt⟩
      simp only [List.length_cons, List.sum_cons]
      have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      omega
