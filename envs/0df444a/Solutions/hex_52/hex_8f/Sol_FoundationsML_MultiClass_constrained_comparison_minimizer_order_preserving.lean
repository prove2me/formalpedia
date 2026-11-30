-- Prove2me | solution 1 for FoundationsML.MultiClass.constrained_comparison_minimizer_order_preserving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:51.148853+00:00
-- url     : https://prove2.me/submissions/95af8da1-93f8-4f7d-8b63-3dd3736da310

import Mathlib

open Finset

theorem solution {K : ℕ} (φ : ℝ → ℝ) (hφ : StrictAnti φ) (q f : Fin K → ℝ)
    (hf0 : ∑ k, f k = 0)
    (hmin : ∀ g : Fin K → ℝ, ∑ k, g k = 0 →
      ∑ c, (1 - q c) * φ (-f c) ≤ ∑ c, (1 - q c) * φ (-g c))
    (i j : Fin K) (hij : q i < q j) :
    f i ≤ f j ∧ (ConvexOn ℝ Set.univ φ → Differentiable ℝ φ → f i < f j) := by
  have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  -- weak part: swap
  have hweak : f i ≤ f j := by
    by_contra hlt
    push Not at hlt
    let σ := Equiv.swap i j
    let g : Fin K → ℝ := fun c => f (σ c)
    have hg0 : ∑ k, g k = 0 := by
      simp only [g]; rw [Equiv.sum_comp σ f]; exact hf0
    have h1 := hmin g hg0
    -- difference
    have hsplit : ∀ h : Fin K → ℝ, ∑ c, (1 - q c) * φ (-h c) =
        (1 - q i) * φ (-h i) + (1 - q j) * φ (-h j) +
          ∑ c ∈ (univ.erase i).erase j, (1 - q c) * φ (-h c) := by
      intro h
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩)]
      ring
    have hrest : ∑ c ∈ (univ.erase i).erase j, (1 - q c) * φ (-g c) =
        ∑ c ∈ (univ.erase i).erase j, (1 - q c) * φ (-f c) := by
      refine sum_congr rfl fun c hc => ?_
      have hcj := ne_of_mem_erase hc
      have hci := ne_of_mem_erase (mem_of_mem_erase hc)
      simp only [g, σ, Equiv.swap_apply_of_ne_of_ne hci hcj]
    rw [hsplit f, hsplit g, hrest] at h1
    have hgi : g i = f j := by simp [g, σ]
    have hgj : g j = f i := by simp [g, σ]
    rw [hgi, hgj] at h1
    have hφlt : φ (-f j) < φ (-f i) := hφ (by linarith)
    nlinarith [mul_pos (sub_pos.2 hφlt) (sub_pos.2 hij)]
  refine ⟨hweak, fun hconv hdiff => ?_⟩
  rcases hweak.lt_or_eq with h | heq
  · exact h
  exfalso
  -- first-order condition along e_i - e_j
  let g : ℝ → Fin K → ℝ := fun ε c => f c + (if c = i then ε else 0) - (if c = j then ε else 0)
  let H : ℝ → ℝ := fun ε => ∑ c, (1 - q c) * φ (-g ε c)
  have hg0 : ∀ ε, ∑ k, g ε k = 0 := by
    intro ε; simp only [g, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hf0]
    ring
  have hloc : IsLocalMin H 0 := by
    refine Filter.Eventually.of_forall fun ε => ?_
    have h0 : H 0 = ∑ c, (1 - q c) * φ (-f c) := by simp [H, g]
    rw [h0]; exact hmin _ (hg0 ε)
  have hterm : ∀ c, HasDerivAt (fun ε => (1 - q c) * φ (-g ε c))
      ((1 - q c) * (deriv φ (-f c) * (-((if c = i then 1 else 0) - (if c = j then 1 else 0))))) 0 := by
    intro c
    have hin : HasDerivAt (fun ε : ℝ => -g ε c)
        (-((if c = i then 1 else 0) - (if c = j then 1 else 0))) 0 := by
      refine HasDerivAt.neg (HasDerivAt.sub ?_ ?_)
      · split_ifs
        · exact (hasDerivAt_id 0).const_add _
        · simpa using hasDerivAt_const (0:ℝ) (f c)
      · split_ifs
        · exact hasDerivAt_id 0
        · exact hasDerivAt_const (0:ℝ) (0:ℝ)
    have := (hdiff _).hasDerivAt.comp (0:ℝ) hin
    have hg00 : -g 0 c = -f c := by simp [g]
    rw [hg00] at this
    exact this.const_mul _
  have hall := HasDerivAt.fun_sum (u := univ) fun c _ => hterm c
  have hD := hloc.hasDerivAt_eq_zero hall
  have hval : ∑ c, (1 - q c) * (deriv φ (-f c) *
      (-((if c = i then 1 else 0) - (if c = j then 1 else 0)))) =
      -((1 - q i) * deriv φ (-f i)) + (1 - q j) * deriv φ (-f j) := by
    have : ∀ c, (1 - q c) * (deriv φ (-f c) *
        (-((if c = i then (1:ℝ) else 0) - (if c = j then 1 else 0)))) =
        (if c = j then (1 - q j) * deriv φ (-f j) else 0) -
          (if c = i then (1 - q i) * deriv φ (-f i) else 0) := by
      intro c
      by_cases hci : c = i
      · subst hci; simp [hne]
      · by_cases hcj : c = j
        · subst hcj; simp [hci]
        · simp [hci, hcj]
    rw [sum_congr rfl fun c _ => this c, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, if_true]; ring
  rw [hval, heq] at hD
  have hd0 : deriv φ (-f j) = 0 := by
    have : (q i - q j) * deriv φ (-f j) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  have hsl := hconv.deriv_le_slope (Set.mem_univ (-f j)) (Set.mem_univ (-f j + 1))
    (by linarith) (hdiff _)
  rw [hd0, slope_def_field] at hsl
  have : φ (-f j + 1) < φ (-f j) := hφ (by linarith)
  have hden : (-f j + 1 - -f j) = 1 := by ring
  rw [hden, div_one] at hsl
  linarith
