-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.uniform_advice_from_averaged_teacher_deficits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:55:09.998778+00:00
-- url     : https://prove2.me/submissions/e11cf951-187d-4323-b047-1f70a1ca8a36

import Theorems.hex_5a.hex_b3.Thm_StudentTeacher976_Adaptivity_uniform_advice_for_positive_universes

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical
private theorem words_mem (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength,List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength,ih]

theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) :
    ∃ F : Word → Word, InFPAdvice i F ∧
      (∀ x a : Word, (F (tup [x,a])).headD false = true → x ∈ L) ∧
      ∀ n k d b : ℕ, 0 < k → 0 < resource q (n*k) → 0 < d → d ≤ k → k-1 ≤ b →
        TupleStudentShape W n k (resource q (n*k)) f →
        (∀ V : Finset Word, (∀ a ∈ V, a ∈ positiveInputs W n) → b < V.card →
          V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k,
            (k-(fixedTrace W f (resource q (n*k)) (T.sort (·≤·)) k).length)) →
        ∃ a : Word,
          a.length ≤ 20*((((k-d)/d+1)*(n+1))+1)*(max k b+1)*(n+W.length.eval n+10) ∧
          ∀ x : Word, x.length = n → ((F (tup [x,a])).headD false = true ↔ x ∈ L) := by
  classical
  obtain ⟨F,hFi,hsound,hdecision⟩ := uniform_advice_for_positive_universes i L W q hq f hf
  refine ⟨F,hFi,hsound,?_⟩
  intro n k d b hk hqpos hd hdk hb hs haverage
  let U : Finset Word := (wordsOfLength n).toFinset.filter fun x => ∃ w, ValidWitness W x w
  have hU : ∀ x, x ∈ U ↔ x ∈ positiveInputs W n := by
    intro x
    simp [U,positiveInputs,words_mem]
  have hscaled : ∀ V ⊆ U, b < V.card → V.card.choose k*d ≤ 1 *
      (∑ T ∈ V.powersetCard k, (k-(fixedTrace W f (resource q (n*k)) (T.sort (·≤·)) k).length)) := by
    intro V hVU hbig
    simpa only [Nat.one_mul] using haverage V (fun x hx => (hU x).mp (hVU hx)) hbig
  obtain ⟨a,ha,hcomplete⟩ := hdecision n k d 1 b hk hqpos hd
    (by simpa only [Nat.one_mul] using hdk) (by omega) hb hs U (fun x hx => (hU x).mp hx) hscaled
  refine ⟨a,by simpa only [Nat.one_mul] using ha,?_⟩
  intro x hlen
  refine ⟨hsound x a,?_⟩
  intro hx
  exact hcomplete x ((hU x).mpr ⟨hlen,(W.represents x).mp hx⟩)
end
