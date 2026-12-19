-- Prove2me | solution 1 for PrimeGap186.size_bias_to_renewal
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:08:49.702651+00:00
-- url     : https://prove2.me/submissions/f99d7353-9519-46d6-bb73-baf24bb06a39

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set
namespace PrimeGap186.SizeBias
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma layer (T : Ω → ℝ) (ht : Measurable T) (hn : ∀ a, 0 ≤ T a)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..x, μ.real {a | T a < y}) =
    ∫ a, max (x - T a) 0 ∂μ := by
  letI : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) x)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  let f := fun y a => if T a < y then (1:ℝ) else 0
  have hf : Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 x)).prod μ) := by
    have e : Function.uncurry f = {p : ℝ × Ω | T p.2 < p.1}.indicator (fun _ => (1:ℝ)) := rfl
    rw [e]
    exact (integrable_const _).indicator (measurableSet_lt (ht.comp measurable_snd) measurable_fst)
  have he (y : ℝ) : μ.real {a | T a < y} = ∫ a, f y a ∂μ := by
    exact (integral_indicator_one (measurableSet_lt ht measurable_const)).symm
  simp_rw [he]
  rw [intervalIntegral_integral_swap hf]
  apply integral_congr_ae
  filter_upwards with a
  rw [intervalIntegral.integral_of_le hx]
  have e : (fun y => f y a) = (Ioi (T a)).indicator (fun _ => (1:ℝ)) := rfl
  rw [e, integral_indicator_const 1 measurableSet_Ioi, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply measurableSet_Ioi]
  have h : Ioi (T a) ∩ Ioc 0 x = Ioc (T a) x := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hn a).trans_lt h.1,h.2⟩⟩
  rw [h]
  exact Real.volume_real_Ioc

lemma stop (T : Ω → ℝ) (ht : Measurable T) (hn : ∀ a, 0 ≤ T a) (x : ℝ) (hx : 0 ≤ x) :
    Integrable (fun a => max (x - T a) 0) μ := by
  apply (integrable_const x).mono' (by fun_prop)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (hn a)) hx

end PrimeGap186.SizeBias
open PrimeGap186

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → ℝ) (ht : Measurable T) (hn : ∀ a, 0 ≤ T a)
    (k x : ℝ) (hk : 0 ≤ k) (hx : 0 < x)
    (hb : (∫ a, (if T a < x then T a else 0) ∂μ) =
      ∫ a, min k (max (x - T a) 0) ∂μ) :
    let F := fun y => μ.real {a | T a < y}
    x * F x = ∫ y in (0:ℝ)..x, 2 * F y - F (y-k) := by
  intro F
  have hF : Monotone F := fun a b hab =>
    measureReal_mono (show {z | T z < a} ⊆ {z | T z < b} from fun _ hz => lt_of_lt_of_le hz hab)
  have hG : Monotone (fun y => F (y-k)) := fun _ _ h => hF (sub_le_sub_right h _)
  let U := fun a => T a + k
  have hu : Measurable U := ht.add_const _
  have un (a : Ω) : 0 ≤ U a := add_nonneg (hn _) hk
  have e (y : ℝ) : F (y-k) = μ.real {a | U a < y} := by
    unfold F U
    simp only [lt_sub_iff_add_lt]
  have h1 := SizeBias.layer (μ := μ) T ht hn x hx.le
  have h2 := SizeBias.layer (μ := μ) U hu un x hx.le
  have hi := SizeBias.stop (μ := μ) T ht hn x hx.le
  have hj := SizeBias.stop (μ := μ) U hu un x hx.le
  have hmin : (∫ a, min k (max (x - T a) 0) ∂μ) =
      (∫ a, max (x-T a) 0 ∂μ) - ∫ a, max (x-U a) 0 ∂μ := by
    rw [← integral_sub hi hj]
    apply integral_congr_ae
    filter_upwards with a
    dsimp [U]
    rcases le_total x (T a) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right hk,
        max_eq_right (show x - (T a + k) ≤ 0 by linarith), sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      rcases le_total k (x - T a) with h'|h'
      · rw [min_eq_left h',max_eq_left (by linarith)]; ring
      · rw [min_eq_right h',max_eq_right (by linarith), sub_zero]
  have htot : (∫ a, (if T a < x then T a else 0) ∂μ) =
      x * F x - ∫ a, max (x - T a) 0 ∂μ := by
    have hw : Integrable ({a | T a < x}.indicator (fun _ => x)) μ :=
      (integrable_const _).indicator (measurableSet_lt ht measurable_const)
    have hval : x * F x = ∫ a, {a | T a < x}.indicator (fun _ => x) a ∂μ := by
      rw [integral_indicator (measurableSet_lt ht measurable_const), setIntegral_const, smul_eq_mul, mul_comm]
    rw [hval, ← integral_sub hw hi]
    apply integral_congr_ae
    filter_upwards with a
    by_cases h : T a < x
    · rw [if_pos h, indicator_of_mem (show a ∈ {a | T a < x} from h),
        max_eq_left (sub_nonneg.mpr h.le)]
      ring
    · rw [if_neg h, indicator_of_notMem (show a ∉ {a | T a < x} from h),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), sub_zero]
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable.const_mul 2) hG.intervalIntegrable,
    intervalIntegral.integral_const_mul]
  simp_rw [e]
  change x * F x = 2 * (∫ y in (0:ℝ)..x, μ.real {a | T a < y}) - _
  rw [h1,h2]
  linarith only [htot,hb,hmin]
