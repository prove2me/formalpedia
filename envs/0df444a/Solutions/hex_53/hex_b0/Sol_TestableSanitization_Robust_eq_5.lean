-- Prove2me | solution 1 for TestableSanitization.Robust.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T05:49:55.459475+00:00
-- url     : https://prove2.me/submissions/cbfc42b3-163c-4719-95e6-7bc26313396b

import Mathlib
import Theorems.hex_cf.hex_76.Thm_TestableSanitization_Robust_lemma_10
open MeasureTheory
open TestableSanitization.Robust

theorem solution (d : ℕ) (hd : 1 ≤ d) (r L e μ τ : ℝ) (hr : 0 < r) (hL : r < L) (he : 0 < e)
    (he' : e ≤ 1 / 8) (hμ : 0 < μ) (hτ : 0 < τ) (_hτ' : τ < 1)
    (D : Measure (Pt d)) [IsProbabilityMeasure D]
    (hD : ∫⁻ x, ENNReal.ofReal ‖x‖ ∂D ≤ ENNReal.ofReal μ)
    (f : Pt d → ℝ) (hf : IsClassifier f) (phiHat : Pt d → ℝ)
    (hacc : ∀ y : Pt d, (∀ i, |y i| ≤ r + μ / τ) → |phiHat y - lns f (sParam d L r) y| ≤ e)
    (g : Pt d → ℝ) (hg : g = fun y => if 3 / 5 < phiHat y then -f y else f y) :
    max (boundaryMass D r g) (D {x | g x ≠ f x}) ≤
        Iso D L f (bParam d L r) + D {x | μ / τ < ‖x‖} ∧
      Iso D L f (bParam d L r) + D {x | μ / τ < ‖x‖} ≤
        NS D L f / ENNReal.ofReal (bParam d L r) + ENNReal.ofReal τ := by


  have hL0 := hr.trans hL
  have good (x : Pt d) (hx : lns f L x ≤ bParam d L r) (hn : ‖x‖ ≤ μ / τ)
      (y : Pt d) (hy : y ∈ Metric.closedBall x r) : g y = f x := by
    have hnorm : ‖y‖ ≤ r + μ / τ := by
      rw [← dist_zero_right]
      exact (dist_triangle y x 0).trans (add_le_add (Metric.mem_closedBall.mp hy)
        (by simpa using hn))
    have ha := abs_le.mp (hacc y fun i => by
      simpa using (PiLp.norm_apply_le y i).trans hnorm)
    have hp := lemma_10 d hd r L e hr hL he he' f hf x hx y hy
    have hm : MeasurableSet {w : Pt d | f (y + w) ≠ f x} :=
      (measurableSet_eq_fun (hf.1.comp (measurable_const.add measurable_id)) measurable_const).compl
    unfold ballLaw at hp
    rw [Measure.map_apply (by fun_prop) hm] at hp
    simp only [Set.preimage_ofPred_eq, zero_add] at hp
    rw [hg]
    dsimp only
    by_cases heq : f y = f x
    · rw [← heq] at hp
      change lns f (sParam d L r) y + e < 2 / 5 at hp
      rw [if_neg (by linarith)]
      exact heq
    · let A := {z : Pt d | f (y + sParam d L r • z) ≠ f x}
      let B := {z : Pt d | f (y + sParam d L r • z) ≠ f y}
      have hu : Set.univ ⊆ A ∪ B := by
        intro z _
        change _ ≠ _ ∨ _ ≠ _
        exact or_iff_not_imp_left.mpr fun h h' => heq (h'.symm.trans (not_not.mp h))
      have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top (U d) A, measure_ne_top (U d) B⟩)
        ((measure_mono hu).trans (measure_union_le A B))
      rw [measure_univ, ENNReal.toReal_one, ENNReal.toReal_add
        (measure_ne_top _ _) (measure_ne_top _ _)] at ht
      change 1 ≤ (U d A).toReal + lns f (sParam d L r) y at ht
      change (U d A).toReal + e < 2 / 5 at hp
      rw [if_pos (by linarith)]
      rcases hf.2 x with h|h <;> rcases hf.2 y with j|j <;> rw [j,h] <;> first | exact (heq (j.trans h.symm)).elim | norm_num
  constructor
  · let S := {x : Pt d | bParam d L r < lns f L x}
    let T := {x : Pt d | μ / τ < ‖x‖}
    apply le_trans _ (measure_union_le (μ := D) S T)
    apply max_le
    · apply measure_mono
      rintro x ⟨z,hz,hne⟩
      by_contra h
      obtain ⟨hx,hn⟩ : lns f L x ≤ bParam d L r ∧ ‖x‖ ≤ μ / τ := by
        simpa [S,T] using h
      exact hne ((good x hx hn x (Metric.mem_closedBall_self hr.le)).trans
        (good x hx hn (x+z) (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz.le)).symm)
    · apply measure_mono
      intro x hne
      by_contra h
      obtain ⟨hx,hn⟩ : lns f L x ≤ bParam d L r ∧ ‖x‖ ≤ μ / τ := by
        simpa [S,T] using h
      exact hne (good x hx hn x (Metric.mem_closedBall_self hr.le))
  · have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
    have hs : 0 < sParam d L r := by
      unfold sParam
      rw [sub_pos, Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt hd0.le, mul_pow]
      norm_num
      nlinarith
    have hb : 0 < bParam d L r := by unfold bParam; positivity
    have hm : Measurable (lnsE f L) := by
      apply measurable_measure_prodMk_left (ν := U d)
        (s := {p : Pt d × Pt d | f (p.1 + L • p.2) ≠ f p.1})
      exact (measurableSet_eq_fun (hf.1.comp (by fun_prop)) (hf.1.comp measurable_fst)).compl
    apply add_le_add
    · refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div hm.aemeasurable
        (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top)
      intro x hx
      exact (ENNReal.ofReal_le_ofReal (le_of_lt hx)).trans ENNReal.ofReal_toReal_le
    · have hm' : Measurable (fun x : Pt d => ENNReal.ofReal ‖x‖) := by fun_prop
      refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm'.aemeasurable
        (ENNReal.ofReal_pos.mpr (div_pos hμ hτ)).ne' ENNReal.ofReal_ne_top).trans ?_)
      · intro x hx
        exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      · apply le_trans (ENNReal.div_le_div_right hD _)
        rw [← ENNReal.ofReal_div_of_pos (div_pos hμ hτ), div_div_cancel₀ hμ.ne']
