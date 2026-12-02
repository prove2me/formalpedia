-- Prove2me | solution 1 for ArbSlowFP.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:56:08.144175+00:00
-- url     : https://prove2.me/submissions/dc2bfc7c-5357-41af-9a5f-39f8ddecc133

import Mathlib
import Definitions.hex_0a.hex_bc.Def_ArbSlowFP_IsFPRun
import Definitions.hex_73.hex_57.Def_ArbSlowFP_ValidFrom
import Definitions.hex_58.hex_45.Def_ArbSlowFP_setupGame

section
open Matrix

namespace ArbSlowFP.Dev.L47

theorem countVec_eq {α : Type*} [DecidableEq α] (q : ℕ → α) (n : ℕ) (b : α) :
    countVec q n b = ∑ s ∈ Finset.range n, if q s = b then (1 : ℝ) else 0 := by
  classical
  simp [countVec, Finset.sum_boole]
  congr

theorem mulVec_countVec {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (q : ℕ → α)
    (n : ℕ) (y : α) : (B *ᵥ countVec q n) y = ∑ s ∈ Finset.range n, B y (q s) := by
  simp only [Matrix.mulVec, dotProduct, countVec_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

theorem procScore_eq {ι : Type*} (A : Matrix ι ι ℚ) (g : ι → ℚ) (w : ℕ → ι) (t : ℕ) (x : ι) :
    procScore A g w t x = g x + ∑ s ∈ Finset.range t, A x (w s) := by
  induction t with
  | zero => simp [procScore, scoreAfter]
  | succ t ih =>
    have : procScore A g w (t + 1) = play A (procScore A g w t) (w t) := by
      simp [procScore, scoreAfter, List.range_succ, List.foldl_append]
    rw [this, Finset.sum_range_succ]
    simp only [play, ih]; ring

theorem tmulVec_countVec {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (q : ℕ → α)
    (n : ℕ) (y : α) : (Bᵀ *ᵥ countVec q n) y = ∑ s ∈ Finset.range n, B (q s) y := by
  rw [mulVec_countVec]; simp

section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem setup_skew (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (g : ι → ℚ) (x y : Option ι) :
    setupGame A g x y = - setupGame A g y x := by
  have hA' : ∀ i j, A i j = - A j i := by
    intro i j; have := congrFun (congrFun hA j) i; simpa using this
  cases x <;> cases y
  · simp [setupGame]
  · simp [setupGame]
  · simp [setupGame]
  · simpa [setupGame] using hA' _ _

theorem minEntry_le (g : ι → ℚ) (x : ι) : minEntry g ≤ g x :=
  Finset.inf'_le _ (Finset.mem_univ x)

theorem mono_step (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (g : ι → ℚ) (w : ℕ → ι)
    (hw : ∀ t, IsUniqueMax (procScore A g w t) (w t)) (t : ℕ) :
    procScore A g w t (w t) ≤ procScore A g w (t + 1) (w (t + 1)) := by
  have hA' : ∀ i j, A i j = - A j i := by
    intro i j; have := congrFun (congrFun hA j) i; simpa using this
  have hAa : A (w t) (w t) = 0 := by have := hA' (w t) (w t); linarith
  have hstep : procScore A g w (t + 1) (w t) = procScore A g w t (w t) := by
    rw [procScore_eq, procScore_eq, Finset.sum_range_succ, hAa]; ring
  by_cases h : w t = w (t + 1)
  · rw [← h] at *; rw [hstep, ← h]
  · have := hw (t + 1) (w t) h
    rw [hstep] at this; exact this.le

theorem mono (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (g : ι → ℚ) (w : ℕ → ι)
    (hw : ∀ t, IsUniqueMax (procScore A g w t) (w t)) (t : ℕ) :
    g (w 0) ≤ procScore A g w t (w t) := by
  induction t with
  | zero => simp [procScore_eq]
  | succ t ih => exact ih.trans (mono_step A hA g w hw t)

theorem key (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (g : ι → ℚ) (w : ℕ → ι)
    (hw : ∀ t, IsUniqueMax (procScore A g w t) (w t)) (q : ℕ → Option ι) (t : ℕ)
    (hq0 : q 0 = none) (hq : ∀ s, s < t → q (s + 1) = some (w s)) :
    rowBR (toReal (setupGame A g)) (countVec q (t + 1)) = {some (w t)} ∧
    colBR (toReal (setupGame A g)) (countVec q (t + 1)) = {some (w t)} ∧
    ∀ x, (toReal (setupGame A g) *ᵥ countVec q (t + 1)) (some x) =
      ((procScore A g w t x + (1 - minEntry g) : ℚ) : ℝ) := by
  classical
  set B := toReal (setupGame A g) with hB
  have hsome : ∀ x, (B *ᵥ countVec q (t + 1)) (some x) =
      ((procScore A g w t x + (1 - minEntry g) : ℚ) : ℝ) := by
    intro x
    rw [mulVec_countVec, Finset.sum_range_succ', hq0, procScore_eq]
    have : ∀ s ∈ Finset.range t, B (some x) (q (s + 1)) = ((A x (w s) : ℚ) : ℝ) := by
      intro s hs
      rw [hq s (Finset.mem_range.mp hs)]; simp [hB, toReal, setupGame]
    rw [Finset.sum_congr rfl this]
    simp [hB, toReal, setupGame, setupVec]
    ring
  have hnone : (B *ᵥ countVec q (t + 1)) none ≤ 0 := by
    rw [mulVec_countVec, Finset.sum_range_succ', hq0]
    have : ∀ s ∈ Finset.range t, B none (q (s + 1)) ≤ 0 := by
      intro s hs
      rw [hq s (Finset.mem_range.mp hs)]
      simp only [hB, toReal, setupGame, Matrix.map_apply, Matrix.of_apply]
      have : (1 : ℚ) ≤ setupVec g (w s) := by
        simp only [setupVec]; linarith [minEntry_le g (w s)]
      have : (1 : ℝ) ≤ ((setupVec g (w s) : ℚ) : ℝ) := by exact_mod_cast this
      push_cast; linarith
    have h2 := Finset.sum_nonpos this
    simp [hB, toReal, setupGame]
    exact h2
  have hmax : ∀ y, y ≠ some (w t) →
      (B *ᵥ countVec q (t + 1)) y < (B *ᵥ countVec q (t + 1)) (some (w t)) := by
    intro y hy
    cases y with
    | none =>
      have h1 : (1 : ℚ) ≤ procScore A g w t (w t) + (1 - minEntry g) := by
        have := mono A hA g w hw t
        have := minEntry_le g (w 0)
        linarith
      have h1' : (1 : ℝ) ≤ ((procScore A g w t (w t) + (1 - minEntry g) : ℚ) : ℝ) := by
        exact_mod_cast h1
      rw [hsome]; linarith
    | some x =>
      have hx : x ≠ w t := fun e => hy (by rw [e])
      rw [hsome, hsome]
      have := hw t x hx
      exact_mod_cast (by linarith : procScore A g w t x + (1 - minEntry g)
        < procScore A g w t (w t) + (1 - minEntry g))
  have hcol : ∀ y, (Bᵀ *ᵥ countVec q (t + 1)) y = - (B *ᵥ countVec q (t + 1)) y := by
    intro y
    rw [tmulVec_countVec, mulVec_countVec, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hB, toReal, Matrix.map_apply]
    rw [setup_skew A hA g (q s) y]; push_cast; ring
  refine ⟨?_, ?_, hsome⟩
  · ext a
    simp only [rowBR, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      have := hmax a hne
      have := h (some (w t))
      linarith
    · rintro rfl a'
      by_cases h : a' = some (w t)
      · rw [h]
      · exact (hmax a' h).le
  · ext a
    simp only [colBR, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      have := hmax a hne
      have := h (some (w t))
      rw [hcol, hcol] at this
      linarith
    · rintro rfl a'
      rw [hcol, hcol]
      by_cases h : a' = some (w t)
      · rw [h]
      · linarith [hmax a' h]

end

end ArbSlowFP.Dev.L47

namespace ArbSlowFP

theorem chk_lemma_4_7 {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℚ) (hA : Aᵀ = -A)
    (g : ι → ℚ) (w : ℕ → ι) (hw : ∀ t, IsUniqueMax (procScore A g w t) (w t)) :
    (∃ i j, IsFPRun (toReal (setupGame A g)) i j ∧ i 0 = none ∧ j 0 = none) ∧
    ∀ i j, IsFPRun (toReal (setupGame A g)) i j → i 0 = none → j 0 = none →
      ∀ t,
        i (t + 1) = some (w t) ∧ j (t + 1) = some (w t) ∧
        rowBR (toReal (setupGame A g)) (countVec j (t + 1)) = {some (w t)} ∧
        colBR (toReal (setupGame A g)) (countVec i (t + 1)) = {some (w t)} ∧
        ∀ x, (toReal (setupGame A g) *ᵥ countVec j (t + 1)) (some x) =
          ((procScore A g w t x + (1 - minEntry g) : ℚ) : ℝ) := by
  classical
  constructor
  · let q : ℕ → Option ι := fun s => Nat.casesOn s none (fun r => some (w r))
    refine ⟨q, q, ?_, rfl, rfl⟩
    intro t
    cases t with
    | zero =>
      have h0 : countVec q 0 = 0 := by funext b; simp [countVec]
      simp [h0, rowBR, colBR]
    | succ t =>
      obtain ⟨h1, h2, -⟩ := Dev.L47.key A hA g w hw q t rfl (fun s _ => rfl)
      refine ⟨?_, ?_⟩
      · rw [h1]; rfl
      · rw [h2]; rfl
  · intro i j hrun hi0 hj0
    have main : ∀ t, i (t + 1) = some (w t) ∧ j (t + 1) = some (w t) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        have hi : ∀ s, s < t → i (s + 1) = some (w s) := fun s hs => (ih s hs).1
        have hj : ∀ s, s < t → j (s + 1) = some (w s) := fun s hs => (ih s hs).2
        obtain ⟨-, hci, -⟩ := Dev.L47.key A hA g w hw i t hi0 hi
        obtain ⟨hrj, -, -⟩ := Dev.L47.key A hA g w hw j t hj0 hj
        have h1 := (hrun (t + 1)).1
        have h2 := (hrun (t + 1)).2
        rw [hrj] at h1
        rw [hci] at h2
        exact ⟨h1, h2⟩
    intro t
    have hi : ∀ s, s < t → i (s + 1) = some (w s) := fun s _ => (main s).1
    have hj : ∀ s, s < t → j (s + 1) = some (w s) := fun s _ => (main s).2
    obtain ⟨-, hci, -⟩ := Dev.L47.key A hA g w hw i t hi0 hi
    obtain ⟨hrj, -, hsc⟩ := Dev.L47.key A hA g w hw j t hj0 hj
    exact ⟨(main t).1, (main t).2, hrj, hci, hsc⟩

end ArbSlowFP
end

theorem solution : type_of% @ArbSlowFP.chk_lemma_4_7 := @ArbSlowFP.chk_lemma_4_7
