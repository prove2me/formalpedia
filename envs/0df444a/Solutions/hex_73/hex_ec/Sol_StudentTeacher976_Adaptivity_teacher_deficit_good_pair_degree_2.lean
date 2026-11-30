-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.teacher_deficit_good_pair_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:38:35.032133+00:00
-- url     : https://prove2.me/submissions/05873cca-f117-4aaa-9da7-df2ff4a7f5b8

import Theorems.hex_cc.hex_76.Thm_StudentTeacher976_Adaptivity_average_teacher_deficit_good_pair_degree

set_option autoImplicit false

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n) (hku : k≤U.card)
    (hfast : ∀V⊆U,V.card=k →
      (fixedTrace W f q (V.sort (·≤·)) k).length+d≤k) :
    ∃S⊆U,S.card=k-1 ∧
      d*(U.card-k+1)≤k*(U.filter fun x=>x∉S ∧ GoodPair W n k q f S x).card := by
  apply average_teacher_deficit_good_pair_degree W f n k q d hk hq hs U hU hku
  calc
    U.card.choose k*d = ∑ _V ∈ U.powersetCard k, d := by simp
    _ ≤ ∑ V ∈ U.powersetCard k, (k-(fixedTrace W f q (V.sort (·≤·)) k).length) := by
      apply Finset.sum_le_sum
      intro V hV
      obtain ⟨hVU,hVk⟩ := Finset.mem_powersetCard.mp hV
      have hh := hfast V hVU hVk
      have hle := Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hh)
      convert hle using 1 <;> congr 6
end
