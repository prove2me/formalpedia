-- Prove2me | solution 1 for QuantumKExtendibility.list_cauchy_schwarz_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:29:23.831819+00:00
-- url     : https://prove2.me/submissions/fe563ce1-90e7-49d4-8eb2-9fddc315900d

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_32.hex_89.Thm_QuantumKExtendibility_cs_cross_bound
import Theorems.hex_23.hex_26.Thm_QuantumKExtendibility_listSumSq_cons
import Theorems.hex_c9.hex_e1.Thm_QuantumKExtendibility_listSum_cons

open QuantumKExtendibility

theorem solution :
    ∀ xs : List Int, listSum xs * listSum xs ≤ (xs.length : Int) * listSumSq xs := by
  intro xs
  induction xs with
  | nil =>
    unfold listSum listSumSq
    simp
  | cons a rest ih =>
    rw [listSum_cons, listSumSq_cons, List.length_cons]
    have hcross := cs_cross_bound a rest
    have hexp : (a + listSum rest) * (a + listSum rest) =
        a * a + 2 * a * listSum rest + listSum rest * listSum rest := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (listSum rest) a]
      have : 2 * a * listSum rest = a * listSum rest + a * listSum rest := by
        rw [Int.two_mul, Int.add_mul]
      omega
    have hrhs : ((rest.length + 1 : Nat) : Int) * (a * a + listSumSq rest) =
        a * a + (rest.length : Int) * (a * a) + listSumSq rest + (rest.length : Int) * listSumSq rest := by
      have h1 : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hexp, hrhs]
    omega
