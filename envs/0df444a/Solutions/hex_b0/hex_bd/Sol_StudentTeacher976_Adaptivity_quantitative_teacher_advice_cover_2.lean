-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.quantitative_teacher_advice_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:41:45.457806+00:00
-- url     : https://prove2.me/submissions/645f4634-a575-4f33-84ab-6b5d30e33ef8

import Theorems.hex_b5.hex_55.Thm_StudentTeacher976_Adaptivity_averaged_deficit_teacher_cover_above_threshold

set_option autoImplicit false

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (hfast : ∀V⊆U,V.card=k → (fixedTrace W f q (V.sort (·≤·)) k).length+d≤k) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card<k ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := by
  have haverage : ∀ V ⊆ U, k-1 < V.card →
      V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length) := by
    intro V hVU hbig
    calc
      V.card.choose k*d = ∑ _T ∈ V.powersetCard k, d := by simp
      _ ≤ ∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length) := by
        apply Finset.sum_le_sum
        intro T hT
        obtain ⟨hTV,hTk⟩ := Finset.mem_powersetCard.mp hT
        have hh := hfast T (hTV.trans hVU) hTk
        have hle := Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hh)
        convert hle using 1 <;> congr 6
  obtain ⟨A,R,hA,hAS,hRU,hR,hcover⟩ := averaged_deficit_teacher_cover_above_threshold W f n k q d
    (k-1) hk hq hd hdk le_rfl hs U hU haverage
  exact ⟨A,R,hA,hAS,hRU,by omega,hcover⟩
end
