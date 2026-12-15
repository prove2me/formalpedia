-- Prove2me | solution 1 for StaticCalendar.lemma_EC_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:12:24.704051+00:00
-- url     : https://prove2.me/submissions/4a1fe369-6eb9-4499-82f1-a2027117cf4a

import Mathlib
import Definitions.hex_bc.hex_a7.Def_StaticCalendar_binomMinExp

open MeasureTheory
open StaticCalendar

noncomputable def bfun (p : ℝ) (T : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * f k

theorem bfun_succ (p : ℝ) (T : ℕ) (f : ℕ → ℝ) :
    bfun p (T + 1) f = (1 - p) * bfun p T f + p * bfun p T (fun k => f (k + 1)) := by
  unfold bfun
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (T + 1 - (k + 1))
      * f (k + 1) = p * ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k)
      * f (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_add_right]; ring
  have h2 : ∑ k ∈ Finset.range (T + 1), (T.choose (k + 1) : ℝ) * p ^ (k + 1) *
      (1 - p) ^ (T + 1 - (k + 1)) * f (k + 1) +
      (((T + 1).choose 0 : ℕ) : ℝ) * p ^ 0 * (1 - p) ^ (T + 1 - 0) * f 0 =
      (1 - p) * ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * f k := by
    have h3 : ∑ k ∈ Finset.range (T + 1), (T.choose (k + 1) : ℝ) * p ^ (k + 1) *
        (1 - p) ^ (T + 1 - (k + 1)) * f (k + 1) +
        (((T + 1).choose 0 : ℕ) : ℝ) * p ^ 0 * (1 - p) ^ (T + 1 - 0) * f 0 =
        ∑ k ∈ Finset.range (T + 2), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T + 1 - k) * f k := by
      rw [Finset.sum_range_succ' _ (T + 1)]
      simp
    rw [h3, Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
      zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show T + 1 - k = (T - k) + 1 by omega]; ring
  rw [← h2, h1]
  ring

theorem min_concave_step (c u y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - y) * min c u + y * min c (u + 1) ≤ min c (u + y) := by
  rcases le_total c u with h | h
  · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]; ring_nf; rfl
  rcases le_total c (u + 1) with h' | h'
  · rw [min_eq_right h, min_eq_left h']
    apply le_min <;> nlinarith
  · rw [min_eq_right h, min_eq_right h']
    rcases le_total c (u + y) with h'' | h''
    · rw [min_eq_left h'']; nlinarith
    · rw [min_eq_right h'']; nlinarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (hc : 0 < c) (T : ℕ) (hT : 0 < T) :
    binomMinExp T (∫ y, y ∂μ) c ≤
      ∫ ω, min c (∑ t, ω t) ∂(Measure.pi fun _ : Fin T => μ) := by
  set p := ∫ y, y ∂μ with hp
  have hid : Integrable (fun y : ℝ => y) μ := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [hμ] with y hy
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hp0 : 0 ≤ p := integral_nonneg_of_ae (by filter_upwards [hμ] with y hy; exact hy.1)
  have hp1 : p ≤ 1 := by
    have : p ≤ ∫ _y, (1 : ℝ) ∂μ :=
      integral_mono_ae hid (integrable_const _) (by filter_upwards [hμ] with y hy; exact hy.2)
    simpa using this
  have hintμ : ∀ (s : ℝ), Integrable (fun y : ℝ => min c (s + y)) μ := by
    intro s
    have := (integrable_const c).inf ((integrable_const s).add hid)
    convert this using 1
    funext y; simp
  have main : ∀ (T : ℕ) (s : ℝ), bfun p T (fun k => min c (s + k)) ≤
      ∫ ω, min c (s + ∑ t, ω t) ∂(Measure.pi fun _ : Fin T => μ) := by
    intro T
    induction T with
    | zero => intro s; simp [bfun]
    | succ T ih =>
      intro s
      have e : ∫ ω, min c (s + ∑ t, ω t) ∂(Measure.pi fun _ : Fin (T + 1) => μ) =
          ∫ z : ℝ × (Fin T → ℝ), min c (s + (z.1 + ∑ t, z.2 t))
            ∂(μ.prod (Measure.pi fun _ : Fin T => μ)) := by
        rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => μ) 0).symm).integral_comp']
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.cons_zero]
        rfl
      have hprod : Integrable (fun z : ℝ × (Fin T → ℝ) => min c (s + (z.1 + ∑ t, z.2 t)))
          (μ.prod (Measure.pi fun _ : Fin T => μ)) := by
        have hco : ∀ t : Fin T, Integrable (fun ω : Fin T → ℝ => ω t)
            (Measure.pi fun _ : Fin T => μ) :=
          fun t => (measurePreserving_eval (fun _ : Fin T => μ) t).integrable_comp_of_integrable hid
        have h1 := hid.comp_fst (Measure.pi fun _ : Fin T => μ)
        have h2 := (integrable_finsetSum Finset.univ fun t _ => hco t).comp_snd μ
        have := (integrable_const c).inf ((integrable_const s).add (h1.add h2))
        convert this using 1
        ext z; simp
      rw [e, integral_prod _ hprod]
      have hstep : ∀ y, bfun p T (fun k => min c ((s + y) + k)) ≤
          ∫ ω, min c (s + (y + ∑ t, ω t)) ∂(Measure.pi fun _ : Fin T => μ) := by
        intro y
        have := ih (s + y)
        simpa [add_assoc] using this
      have hBint : Integrable (fun y => bfun p T (fun k => min c ((s + y) + k))) μ := by
        unfold bfun
        refine integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _
        have := hintμ (s + k)
        convert this using 2 with y
        ring_nf
      calc bfun p (T + 1) (fun k => min c (s + k))
          = ∫ y, ((1 - y) * bfun p T (fun k => min c (s + k)) +
              y * bfun p T (fun k => min c (s + 1 + k))) ∂μ := by
            have hB1 : bfun p T (fun k => min c (s + ((k + 1 : ℕ) : ℝ))) =
                bfun p T (fun k => min c (s + 1 + k)) := by
              unfold bfun
              refine Finset.sum_congr rfl fun k _ => ?_
              push_cast; ring_nf
            rw [bfun_succ, integral_add, integral_mul_const, integral_mul_const, integral_sub,
              integral_const]
            · simp only [probReal_univ, smul_eq_mul, one_mul, ← hp]
              rw [hB1]
            · exact integrable_const _
            · exact hid
            · exact ((integrable_const _).sub hid).mul_const _
            · exact hid.mul_const _
        _ ≤ ∫ y, bfun p T (fun k => min c ((s + y) + k)) ∂μ := by
            refine integral_mono_ae ?_ hBint ?_
            · exact (((integrable_const _).sub hid).mul_const _).add (hid.mul_const _)
            filter_upwards [hμ] with y hy
            unfold bfun
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k hk => ?_
            have hcoef : 0 ≤ (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) := by
              apply mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp0 _))
              exact pow_nonneg (by linarith) _
            have := min_concave_step c (s + k) y hy.1 hy.2
            dsimp only
            rw [show s + 1 + (k : ℝ) = s + k + 1 by ring, show s + y + (k : ℝ) = s + k + y by ring]
            nlinarith
        _ ≤ _ := by
            refine integral_mono hBint ?_ hstep
            exact hprod.integral_prod_left
  have := main T 0
  simpa [bfun, binomMinExp] using this
