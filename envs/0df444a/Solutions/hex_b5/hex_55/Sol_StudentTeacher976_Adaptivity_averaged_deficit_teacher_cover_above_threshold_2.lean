-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.averaged_deficit_teacher_cover_above_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:51:57.808329+00:00
-- url     : https://prove2.me/submissions/24ec8521-7d47-40bc-9a90-f2ee91debe7f

import Theorems.hex_b6.hex_a1.Thm_StudentTeacher976_Adaptivity_scaled_averaged_deficit_teacher_cover

set_option autoImplicit false

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d b : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k) (hb : k-1≤b)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (haverage : ∀ V ⊆ U, b < V.card →
      V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length)) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card≤b ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := by
  have hscaled : ∀ V ⊆ U, b < V.card → V.card.choose k*d ≤ 1 *
      (∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length)) := by
    intro V hVU hbig
    simpa only [Nat.one_mul] using haverage V hVU hbig
  simpa only [Nat.one_mul] using
    scaled_averaged_deficit_teacher_cover W f n k q d 1 b hk hq hd
      (by simpa only [Nat.one_mul] using hdk) (by omega) hb hs U hU hscaled
end
