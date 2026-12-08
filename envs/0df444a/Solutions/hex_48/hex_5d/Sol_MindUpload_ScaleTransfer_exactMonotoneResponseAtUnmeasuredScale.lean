-- Prove2me | solution 1 for MindUpload.ScaleTransfer.exactMonotoneResponseAtUnmeasuredScale
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:48:40.972155+00:00
-- url     : https://prove2.me/submissions/13555429-17bb-4e3d-b36d-ab26bd224d7e

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

def advance (x y : ℝ) : ℝ := max 0 (x - y)

theorem solution
    {I : Type*} (S : Finset I) (hS : S.Nonempty) (s l u : I → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (z v : ℝ) :
    (∃ f : ℝ → ℝ, (∀ x y, f x - f y ≤ K * advance x y) ∧
      (∀ i ∈ S, l i ≤ f (s i) ∧ f (s i) ≤ u i) ∧ f z = v) ↔
    (∀ i ∈ S, ∀ j ∈ S, l i - u j ≤ K * advance (s i) (s j)) ∧
    (∀ i ∈ S, l i - v ≤ K * advance (s i) z ∧
      v - u i ≤ K * advance z (s i)) := by
  -- Triangle inequality for `advance`: `a - y = (a - x) + (x - y)`.
  have key : ∀ a x y : ℝ, advance a y ≤ advance a x + advance x y := by
    intro a x y
    have h1 : a - x ≤ advance a x := le_max_right _ _
    have h2 : x - y ≤ advance x y := le_max_right _ _
    have h0 : (0 : ℝ) ≤ advance a x + advance x y :=
      add_nonneg (le_max_left _ _) (le_max_left _ _)
    show max 0 (a - y) ≤ max 0 (a - x) + max 0 (x - y)
    apply max_le h0
    linarith
  -- Each lower-bound generator `x ↦ c - K * advance a x` satisfies the shape constraint.
  have gen : ∀ (c a x y : ℝ),
      (c - K * advance a x) - (c - K * advance a y) ≤ K * advance x y := by
    intro c a x y
    have hmul := mul_le_mul_of_nonneg_left (key a x y) hK
    rw [mul_add] at hmul
    linarith
  constructor
  · rintro ⟨f, hf_lip, hf_range, hf_z⟩
    constructor
    · intro i hi j hj
      have hi' := hf_range i hi
      have hj' := hf_range j hj
      have h := hf_lip (s i) (s j)
      linarith
    · intro i hi
      have hi' := hf_range i hi
      have h1 := hf_lip (s i) z
      have h2 := hf_lip z (s i)
      rw [hf_z] at h1 h2
      constructor <;> linarith
  · rintro ⟨hpair, hz⟩
    -- The lower envelope: maximum of the finitely many lower bounds and the bound from `z`.
    let F : ℝ → ℝ := fun x =>
      max (S.sup' hS (fun i => l i - K * advance (s i) x)) (v - K * advance z x)
    have hF : ∀ x, F x =
        max (S.sup' hS (fun i => l i - K * advance (s i) x)) (v - K * advance z x) :=
      fun x => rfl
    have hself : ∀ t : ℝ, advance t t = 0 := by
      intro t
      simp [advance]
    refine ⟨F, ?_, ?_, ?_⟩
    · intro x y
      rw [hF x, hF y]
      obtain ⟨i, hi, hix⟩ :=
        Finset.exists_mem_eq_sup' hS (fun i => l i - K * advance (s i) x)
      have hix' : S.sup' hS (fun i => l i - K * advance (s i) x) =
          l i - K * advance (s i) x := hix
      have hA : S.sup' hS (fun i => l i - K * advance (s i) x) ≤
          max (S.sup' hS (fun i => l i - K * advance (s i) y)) (v - K * advance z y) +
            K * advance x y := by
        rw [hix']
        have hgen := gen (l i) (s i) x y
        have hle : l i - K * advance (s i) y ≤
            S.sup' hS (fun i => l i - K * advance (s i) y) :=
          Finset.le_sup' (fun i => l i - K * advance (s i) y) hi
        have hle2 : l i - K * advance (s i) y ≤
            max (S.sup' hS (fun i => l i - K * advance (s i) y)) (v - K * advance z y) :=
          le_trans hle (le_max_left _ _)
        linarith
      have hgz : v - K * advance z x ≤
          max (S.sup' hS (fun i => l i - K * advance (s i) y)) (v - K * advance z y) +
            K * advance x y := by
        have hgen := gen v z x y
        have hle : v - K * advance z y ≤
            max (S.sup' hS (fun i => l i - K * advance (s i) y)) (v - K * advance z y) :=
          le_max_right _ _
        linarith
      have hmax := max_le hA hgz
      linarith
    · intro i hi
      rw [hF (s i)]
      constructor
      · have hle : l i - K * advance (s i) (s i) ≤
            S.sup' hS (fun j => l j - K * advance (s j) (s i)) :=
          Finset.le_sup' (fun j => l j - K * advance (s j) (s i)) hi
        rw [hself (s i)] at hle
        simp only [mul_zero, sub_zero] at hle
        exact le_trans hle (le_max_left _ _)
      · apply max_le
        · apply Finset.sup'_le hS
          intro j hj
          show l j - K * advance (s j) (s i) ≤ u i
          have h := hpair j hj i hi
          linarith
        · have h := (hz i hi).2
          linarith
    · rw [hF z]
      apply le_antisymm
      · apply max_le
        · apply Finset.sup'_le hS
          intro i hi
          show l i - K * advance (s i) z ≤ v
          have h := (hz i hi).1
          linarith
        · rw [hself z]
          simp
      · have hle : v - K * advance z z ≤
            max (S.sup' hS (fun i => l i - K * advance (s i) z)) (v - K * advance z z) :=
          le_max_right _ _
        rw [hself z] at hle ⊢
        simp only [mul_zero, sub_zero] at hle ⊢
        exact hle
