-- Prove2me | solution 1 for StretchDepth.divergence_implies_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:55:55.251765+00:00
-- url     : https://prove2.me/submissions/dff5bb8e-f755-416a-9541-54a275f17a56

import Mathlib
import Definitions.hex_18.hex_61.Def_StretchDepth_Qset

set_option autoImplicit false

namespace SDQ
open StretchDepth QAlgorithms

variable {n N m M : ℕ}

theorem run_update (F : Bits n → Bits N) (w : Bits n) (z : Bits N) (t : RoundTree n N M)
    (hw : w ∉ (queriesOf F t).flatten) : run (Function.update F w z) t = run F t := by
  induction t with
  | output y => rfl
  | round ws k ih =>
    simp only [queriesOf, List.flatten_cons, List.mem_append, not_or] at hw
    have hans : (fun i : Fin ws.length => Function.update F w z (ws.get i)) =
        fun i => F (ws.get i) := by
      funext i
      have : ws.get i ≠ w := fun h => hw.1 (h ▸ List.get_mem ws i)
      rw [Function.update_of_ne this]
    simp only [run]
    rw [hans]
    exact ih _ hw.2

theorem eval_congr {ι κ α : Type*} (t : DecisionTree ι κ α) (x x' : ι → κ)
    (h : ∀ i ∈ pathQueries t x, x' i = x i) : t.eval x' = t.eval x := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    simp only [pathQueries, List.mem_cons] at h
    simp only [DecisionTree.eval]
    rw [h i (Or.inl rfl)]
    exact ih _ (fun j hj => h j (Or.inr hj))

theorem part_a (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (t : QProc n N M) (G : Bits n → Bits N) (S : Finset (Bits n)) (w : Bits n) (z : Bits N)
    (hw : w ∉ Qset H wit t G (insert w S)) :
    ∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S)) i =
          oracle G (testOf H (freeOn G (insert w S))) i := by
  intro i hi
  have hQ : ∀ s ∈ (match i with
      | Sum.inl w => ({w} : Finset (Bits n))
      | Sum.inr y =>
        if testOf H (freeOn G (insert w S)) y = true then
          (queriesOf (wit (freeOn G (insert w S)) y).2
            (H (wit (freeOn G (insert w S)) y).1)).flatten.toFinset
        else ∅), s ≠ w := by
    intro s hs hsw
    apply hw
    unfold Qset
    rw [Finset.mem_biUnion]
    exact ⟨i, List.mem_toFinset.mpr hi, hsw ▸ hs⟩
  rcases i with w' | y
  · have hne : w' ≠ w := hQ w' (Finset.mem_singleton_self _)
    simp only [oracle, Sum.elim_inl, Function.update_of_ne hne]
  · simp only [oracle, Sum.elim_inr, Sum.inr.injEq]
    -- ρ1 extends ρ+
    have hext : ∀ F : Bits n → Bits N, Extends F (freeOn (Function.update G w z) S) →
        Extends F (freeOn G (insert w S)) := by
      intro F hF w' a ha
      unfold freeOn at ha
      by_cases h1 : w' ∈ insert w S
      · rw [if_pos h1] at ha; cases ha
      · rw [if_neg h1] at ha
        have hw' : w' ≠ w := fun h => h1 (h ▸ Finset.mem_insert_self _ _)
        have hS : w' ∉ S := fun h => h1 (Finset.mem_insert_of_mem h)
        apply hF w' a
        unfold freeOn
        rw [if_neg hS, Function.update_of_ne hw']
        exact ha
    have hT : testOf H (freeOn (Function.update G w z) S) y =
        testOf H (freeOn G (insert w S)) y := by
      classical
      by_cases hTp : testOf H (freeOn G (insert w S)) y = true
      · rw [hTp]
        obtain ⟨hF0, hrun⟩ := hwit _ _ hTp
        set F0 := (wit (freeOn G (insert w S)) y).2
        set x0 := (wit (freeOn G (insert w S)) y).1
        have hnq : w ∉ (queriesOf F0 (H x0)).flatten := by
          intro hmem
          have := hQ w (by simp only [hTp, if_true]; exact List.mem_toFinset.mpr hmem)
          exact this rfl
        unfold testOf
        rw [decide_eq_true_iff]
        refine ⟨Function.update F0 w z, ?_, x0, by rw [run_update F0 w z _ hnq]; exact hrun⟩
        intro w' a ha
        unfold freeOn at ha
        by_cases hS : w' ∈ S
        · rw [if_pos hS] at ha; cases ha
        · rw [if_neg hS] at ha
          by_cases hww : w' = w
          · subst hww
            rw [Function.update_self] at ha
            rw [Function.update_self]; exact Option.some.inj ha
          · rw [Function.update_of_ne hww] at ha ⊢
            apply hF0 w' a
            unfold freeOn
            have : w' ∉ insert w S := by
              rw [Finset.mem_insert, not_or]; exact ⟨hww, hS⟩
            rw [if_neg this]; exact ha
      · have hf : testOf H (freeOn G (insert w S)) y = false := by simpa using hTp
        rw [hf]
        unfold testOf at hf ⊢
        rw [decide_eq_false_iff_not] at hf ⊢
        rintro ⟨F, hF, x, hx⟩
        exact hf ⟨F, hext F hF, x, hx⟩
    rw [hT]

end SDQ

open StretchDepth QAlgorithms in
theorem solution {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (t : QProc n N M) (G : Bits n → Bits N) (S : Finset (Bits n)) (w : Bits n) (z : Bits N)
    (hw : w ∉ Qset H wit t G (insert w S)) :
    (∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S)) i =
          oracle G (testOf H (freeOn G (insert w S))) i) ∧
      (∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle G (testOf H (freeOn G S)) i = oracle G (testOf H (freeOn G (insert w S))) i) ∧
      t.eval (oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S))) =
        t.eval (oracle G (testOf H (freeOn G (insert w S)))) ∧
      t.eval (oracle G (testOf H (freeOn G S))) =
        t.eval (oracle G (testOf H (freeOn G (insert w S)))) := by
  have ha := SDQ.part_a H wit hwit t G S w z hw
  have hb : ∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
      oracle G (testOf H (freeOn G S)) i = oracle G (testOf H (freeOn G (insert w S))) i := by
    have := SDQ.part_a H wit hwit t G S w (G w) hw
    simpa only [Function.update_eq_self] using this
  exact ⟨ha, hb, SDQ.eval_congr t _ _ ha, SDQ.eval_congr t _ _ hb⟩

