-- Prove2me | solution 1 for BoundedPrimeGap.dhl_implies_gap_158
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T12:54:45.660922+00:00
-- url     : https://prove2.me/submissions/8e1444f9-29d2-43a3-8bef-fd49de458ab9

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_78.hex_12.Def_HexagonJointPositions
import Theorems.hex_77.hex_fc.Thm_BoundedPrimeGap_joint_admissible_diameter

open BoundedPrimeGap

theorem solution :
    DHL 35 2 →
    {p : ℕ | Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 158}.Infinite := by
  intro hdhl
  have hadm := joint_admissible_diameter.1
  have hinf := hdhl jointPositions hadm
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hnN⟩ := hinf.exists_gt N
  change 2 ≤ (Finset.univ.filter fun i : Fin 35 => (n + jointPositions i).Prime).card at hn
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hn
  have pair : ∀ a b : Fin 35, (n + jointPositions a).Prime → (n + jointPositions b).Prime →
      a < b → ∃ p ∈ {p : ℕ | Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 158}, N < p := by
    intro a b ha hb hab
    have hlt := hadm.1 hab
    have hup : jointPositions b ≤ 158 := hadm.1.monotone (show b ≤ 34 by omega)
    exact ⟨n + jointPositions a, ⟨ha, n + jointPositions b, hb, by omega, by omega⟩, by omega⟩
  have hpi := (Finset.mem_filter.mp hi).2
  have hpj := (Finset.mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact pair i j hpi hpj hij
  · exact pair j i hpj hpi hji
