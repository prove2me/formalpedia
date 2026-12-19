-- Prove2me | solution 1 for HumanAIProd.proposition_E_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:46.876793+00:00
-- url     : https://prove2.me/submissions/4d854c47-b391-4144-bb1e-0a30f3992c44

import Mathlib
import Definitions.hex_33.hex_67.Def_HumanAIProd_Convex

open HumanAIProd Set Filter

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩

private lemma firstOrder (f d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x) (hd : Continuous d)
    (hm : StrictAntiOn d (Ici 0)) {R : ℝ} (hR : 0 ≤ R) (hr : d R < 0) :
    0 ≤ largestMaximizer f ∧ largestMaximizer f ≤ R ∧ d (largestMaximizer f) ≤ 0 ∧
      (0 < largestMaximizer f → d (largestMaximizer f) = 0) := by
  obtain ⟨x,hx,h0,he⟩ : ∃ x ∈ Icc (0:ℝ) R, d x ≤ 0 ∧ (0 < x → d x = 0) := by
    by_cases h : d 0 ≤ 0
    · exact ⟨0, ⟨le_rfl,hR⟩,h,fun hl => (lt_irrefl _ hl).elim⟩
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hR hd.continuousOn (show 0 ∈ Icc (d R) (d 0) from
      ⟨hr.le, (not_le.mp h).le⟩)
    exact ⟨x,hx,hx'.le,fun _ => hx'⟩
  have diff : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have down : StrictAntiOn f (Ici x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) diff.continuous.continuousOn
    intro y hy
    rw [interior_Ici,mem_Ioi] at hy
    rw [(hf y).deriv]
    exact (hm hx.1 (hx.1.trans hy.le) hy).trans_le h0
  have up : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) diff.continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    rw [(hf y).deriv, ← he (hy.1.trans hy.2)]
    exact hm hy.1.le hx.1 hy.2
  have eq : largestMaximizer f = x := by
    refine identify f x hx.1 ?_ (fun y hy => down (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy)
    intro y hy
    rcases le_total y x with h | h
    · exact up.monotoneOn ⟨hy,h⟩ ⟨hx.1,le_rfl⟩ h
    · exact down.antitoneOn (mem_Ici.mpr le_rfl) h h
  rw [eq]
  exact ⟨hx.1,hx.2,h0,he⟩

theorem solution (p c : ℝ → ℝ) (hpc : IsConvexModel p c) :
    ∀ s a s' a' : ℝ, 0 ≤ s → 0 ≤ a → 0 ≤ s' → 0 ≤ a' →
      (s + a ≤ s' + a' → effortC p c s' a' ≤ effortC p c s a) ∧
        (s + a < s' + a' → pstarC p c s a < pstarC p c s' a') := by
  have P := hpc.p_concave.strictAntiOn_deriv (fun x _ => hpc.p_diff x)
  have C := hpc.c_convex.strictMonoOn_deriv (fun x _ => hpc.c_diff x)
  obtain ⟨x,R,hx,hR,hlt⟩ := hpc.limits
  have spec (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
      0 ≤ effortC p c s a ∧ effortC p c s a ≤ x+R ∧
      deriv p (s + effortC p c s a + a) - deriv c (effortC p c s a) ≤ 0 ∧
      (0 < effortC p c s a → deriv p (s + effortC p c s a + a) - deriv c (effortC p c s a) = 0) := by
    apply firstOrder (fun e => p (s+e+a) - c e) (fun e => deriv p (s+e+a) - deriv c e) _ _ _ (add_nonneg hx hR)
    · exact sub_neg.mpr (lt_of_le_of_lt (P.antitoneOn hx (show 0 ≤ s+(x+R)+a by linarith) (by linarith))
        (hlt.trans_le (C.monotoneOn hR (add_nonneg hx hR) (by linarith))))
    · intro e
      simpa [Function.comp_def] using! (((hpc.p_diff (s+e+a)).hasDerivAt.comp e
        (((hasDerivAt_id' e).const_add s).add_const a)).sub (hpc.c_diff e).hasDerivAt)
    · have hp := hpc.p_diff2.continuous
      have hc := hpc.c_diff2.continuous
      fun_prop
    · intro i hi j hj hij
      exact sub_lt_sub (P (add_nonneg (add_nonneg hs hi) ha) (add_nonneg (add_nonneg hs hj) ha)
        (by linarith)) (C hi hj hij)
  intro s a t b hs ha ht hb
  obtain ⟨hu,_,hU,hu'⟩ := spec s a hs ha
  obtain ⟨hv,_,hV,hv'⟩ := spec t b ht hb
  have H := add_nonneg (add_nonneg hs hu) ha
  have K := add_nonneg (add_nonneg ht hv) hb
  constructor
  · intro h
    by_contra! hl
    linarith only [hU,hv' (hu.trans_lt hl),P H K (by linarith),C hu hv hl]
  · intro h
    apply hpc.p_mono H K
    by_contra! hl
    have he : effortC p c t b < effortC p c s a := by linarith
    linarith only [hV,hu' (hv.trans_lt he),P.antitoneOn K H hl,C hv hu he]
