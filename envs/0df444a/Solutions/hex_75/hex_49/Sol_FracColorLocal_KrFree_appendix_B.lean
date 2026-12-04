-- Prove2me | solution 1 for FracColorLocal.KrFree.appendix_B
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:39:32.743999+00:00
-- url     : https://prove2.me/submissions/5838d1ff-20ea-4e48-819b-39aab0dcc9ac

import Mathlib
import Definitions.hex_41.hex_e7.Def_FracColorLocal_KrFree_Entropy

open Real Set

namespace PinskerAux

lemma hasDerivAt_H {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t + 1) * log t - 2 * (t - 1))
      (log t + (t + 1) / t - 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t + 1) * log t) (1 * log t + (t + 1) * t⁻¹) t :=
    ((hasDerivAt_id t).add_const 1).mul (hasDerivAt_log ht.ne')
  have h2 : HasDerivAt (fun t : ℝ => 2 * (t - 1)) (2 * 1) t :=
    ((hasDerivAt_id t).sub_const 1).const_mul 2
  refine (h1.sub h2).congr_deriv ?_
  rw [div_eq_mul_inv]; ring

lemma H_mono : MonotoneOn (fun t : ℝ => (t + 1) * log t - 2 * (t - 1)) (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) ?_ ?_ ?_
    (f' := fun t => log t + (t + 1) / t - 2)
  · intro x hx
    exact (hasDerivAt_H hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_H hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : (0 : ℝ) < x := hx
    have := one_sub_inv_le_log_of_pos hx'
    have e : (x + 1) / x = 1 + x⁻¹ := by field_simp
    rw [e]
    linarith

lemma H_nonpos {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : (t + 1) * log t - 2 * (t - 1) ≤ 0 := by
  have := H_mono ht (show (1 : ℝ) ∈ Ioi 0 by norm_num) h1
  simpa using this

lemma H_nonneg {t : ℝ} (h1 : 1 ≤ t) : 0 ≤ (t + 1) * log t - 2 * (t - 1) := by
  have := H_mono (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show t ∈ Ioi 0 from by
    simp only [mem_Ioi]; linarith) h1
  simpa using this

lemma hasDerivAt_G {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (2 * t + 4) * (t * log t - t + 1) - 3 * (t - 1) ^ 2)
      (4 * ((t + 1) * log t - 2 * (t - 1))) t := by
  have hl := hasDerivAt_log ht.ne'
  have h1 : HasDerivAt (fun t : ℝ => t * log t - t + 1) (1 * log t + t * t⁻¹ - 1) t :=
    (((hasDerivAt_id t).mul hl).sub (hasDerivAt_id t)).add_const 1
  have h2 : HasDerivAt (fun t : ℝ => 2 * t + 4) (2 * 1) t :=
    ((hasDerivAt_id t).const_mul 2).add_const 4
  have h3 : HasDerivAt (fun t : ℝ => 3 * (t - 1) ^ 2) (3 * (2 * (t - 1) ^ 1 * 1)) t :=
    (((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3
  refine ((h2.mul h1).sub h3).congr_deriv ?_
  rw [mul_inv_cancel₀ ht.ne']; ring

lemma G_nonneg {t : ℝ} (ht : 0 < t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * log t - t + 1) := by
  set G := fun t : ℝ => (2 * t + 4) * (t * log t - t + 1) - 3 * (t - 1) ^ 2 with hG
  have G1 : G 1 = 0 := by simp [hG]
  suffices 0 ≤ G t by simp only [hG] at this; linarith
  rcases le_total t 1 with h | h
  · have anti : AntitoneOn G (Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        (f' := fun t => 4 * ((t + 1) * log t - 2 * (t - 1)))
      · intro x hx
        exact (hasDerivAt_G hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hasDerivAt_G hx.1).hasDerivWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        have := H_nonpos hx.1 hx.2.le
        linarith
    have := anti ⟨ht, h⟩ ⟨one_pos, le_refl (1:ℝ)⟩ h
    linarith
  · have mono : MonotoneOn G (Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) ?_ ?_ ?_
        (f' := fun t => 4 * ((t + 1) * log t - 2 * (t - 1)))
      · intro x hx
        exact (hasDerivAt_G (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hasDerivAt_G (lt_trans one_pos hx)).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have := H_nonneg (le_of_lt hx)
        linarith
    have := mono (Set.mem_Ici.mpr (le_refl (1:ℝ))) (Set.mem_Ici.mpr h) h
    linarith

/-- Pointwise bound: `3 (a - b)² ≤ (2a + 4b) (a log(a/b) - a + b)` for `a ≥ 0`, `b > 0`. -/
lemma pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    3 * (a - b) ^ 2 ≤ (2 * a + 4 * b) * (a * log (a / b) - a + b) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simp
    nlinarith
  · have hG := G_nonneg (div_pos h hb)
    have e1 : 3 * (a - b) ^ 2 = b ^ 2 * (3 * (a / b - 1) ^ 2) := by
      field_simp
    have e2 : (2 * a + 4 * b) * (a * log (a / b) - a + b) =
        b ^ 2 * ((2 * (a / b) + 4) * (a / b * log (a / b) - a / b + 1)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hG (by positivity)

lemma pointwise_d_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * log (a / b) - a + b := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp; exact hb.le
  · have := one_sub_inv_le_log_of_pos (div_pos h hb)
    rw [inv_div] at this
    have : a * (1 - b / a) ≤ a * log (a / b) := mul_le_mul_of_nonneg_left this h.le
    have e : a * (1 - b / a) = a - b := by field_simp
    linarith

end PinskerAux

open PinskerAux in
theorem solution {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (hfin : FracColorLocal.KrFree.klDiv p q ≠ ⊤) :
    FracColorLocal.KrFree.tvDist p q ≤
      Real.sqrt ((FracColorLocal.KrFree.klDiv p q).toReal / 2) := by
  classical
  unfold FracColorLocal.KrFree.klDiv at hfin ⊢
  have hno : ¬ ∃ y, 0 < p y ∧ q y = 0 := by
    intro h; exact hfin (if_pos h)
  rw [if_neg hno, EReal.toReal_coe]
  push Not at hno
  -- off the support of `q`, `p` vanishes too
  have hpz : ∀ y, q y = 0 → p y = 0 := fun y hy =>
    le_antisymm (not_lt.mp fun h => hno y h hy) (hp0 y)
  set d : ι → ℝ := fun y => p y * log (p y / q y) - p y + q y with hd
  have hsum : ∑ y, p y * log (p y / q y) = ∑ y, d y := by
    simp only [hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1]; ring
  have key : ∀ y, |p y - q y| ^ 2 ≤ ((2 * p y + 4 * q y) / 3) * d y ∧ 0 ≤ d y := by
    intro y
    rcases (hq0 y).eq_or_lt with h | h
    · have hp := hpz y h.symm
      simp [hd, hp, ← h]
    · have := pointwise (hp0 y) h
      refine ⟨?_, pointwise_d_nonneg (hp0 y) h⟩
      rw [sq_abs]
      simp only [hd]
      linarith
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun y => |p y - q y|) (f := fun y => (2 * p y + 4 * q y) / 3) (g := d)
    (fun y _ => by have := hp0 y; have := hq0 y; positivity)
    (fun y _ => (key y).2) (fun y _ => (key y).1)
  have hf : ∑ y, (2 * p y + 4 * q y) / 3 = 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]
    norm_num
  rw [hf] at cs
  rw [hsum]
  unfold FracColorLocal.KrFree.tvDist
  apply Real.le_sqrt_of_sq_le
  have : 0 ≤ ∑ y, |p y - q y| := Finset.sum_nonneg fun y _ => abs_nonneg _
  nlinarith
