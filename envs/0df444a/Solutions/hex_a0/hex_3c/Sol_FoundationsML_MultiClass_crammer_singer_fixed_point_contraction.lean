-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_fixed_point_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:45:05.568128+00:00
-- url     : https://prove2.me/submissions/479423d4-73b1-4f1a-a879-254de44c86a1

import Mathlib

open Finset in
theorem solution (k : ℕ) (hk : 1 ≤ k) (D : Fin k → ℝ) (θs : ℝ)
    (hθs : ∑ r, min θs (D r) = ∑ r, D r - 1)
    (θ : ℕ → ℝ) (hθ1 : ∃ r, θ 1 ≤ D r)
    (hrec : ∀ l, θ (l + 1) = (1 / k) * ∑ r, max (θ l) (D r) - 1 / k) :
    θs = (1 / k) * ∑ r, max θs (D r) - 1 / k ∧
    ∀ l, 1 ≤ l → |θ (l + 1) - θs| ≤ (1 - 1 / k) * |θ l - θs| := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨rM, -, hrM⟩ := exists_max_image univ D univ_nonempty
  set F : ℝ → ℝ := fun t => (1 / k) * ∑ r, max t (D r) - 1 / k with hF
  -- Eq. (38): fixed point
  have hfix : θs = F θs := by
    have h : ∀ r, min θs (D r) = θs + D r - max θs (D r) := by
      intro r; rw [← min_add_max θs (D r)]; ring
    rw [sum_congr rfl fun r _ => h r, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hθs
    simp only [hF]
    field_simp
    linarith
  have hFmono : Monotone F := by
    intro a b hab
    simp only [hF]
    gcongr with r
  have hFM : F (D rM) ≤ D rM := by
    simp only [hF]
    rw [sum_congr rfl fun r _ => max_eq_left (hrM r (mem_univ _)), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linarith
  have hθsM : θs ≤ D rM := by
    by_contra h; push Not at h
    have : ∑ r, min θs (D r) = ∑ r, D r :=
      sum_congr rfl fun r _ => min_eq_right ((hrM r (mem_univ _)).trans h.le)
    linarith
  have hθM : ∀ l, 1 ≤ l → θ l ≤ D rM := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => obtain ⟨r, hr⟩ := hθ1; exact hr.trans (hrM r (mem_univ _))
    | succ n hn ih =>
      rw [hrec n]
      exact (hFmono ih).trans hFM
  -- contraction
  have hcon : ∀ a b, a ≤ D rM → b ≤ D rM → |F a - F b| ≤ (1 - 1 / k) * |a - b| := by
    intro a b ha hb
    have e : F a - F b = (1 / k) * ∑ r, (max a (D r) - max b (D r)) := by
      simp only [hF]; rw [sum_sub_distrib]; ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have h1 : |∑ r, (max a (D r) - max b (D r))| ≤
        ∑ r, (if r = rM then 0 else |a - b|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      split_ifs with hr
      · subst hr; rw [max_eq_right ha, max_eq_right hb]; simp
      · exact abs_max_sub_max_le_abs a b (D r)
    have h2 : ∑ r, (if r = rM then (0 : ℝ) else |a - b|) = (k - 1) * |a - b| := by
      have : ∀ r, (if r = rM then (0 : ℝ) else |a - b|) = |a - b| - if r = rM then |a - b| else 0 := by
        intro r; split_ifs <;> ring
      rw [sum_congr rfl fun r _ => this r, sum_sub_distrib, sum_ite_eq' univ rM, if_pos (mem_univ _),
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h2] at h1
    calc 1 / k * |∑ r, (max a (D r) - max b (D r))| ≤ 1 / k * ((k - 1) * |a - b|) := by gcongr
      _ = (1 - 1 / k) * |a - b| := by field_simp
  refine ⟨hfix, fun l hl => ?_⟩
  rw [hrec l]
  conv_lhs => rw [hfix]
  exact hcon _ _ (hθM l hl) hθsM
