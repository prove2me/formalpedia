-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_clamped_evaluation_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:04:34.107039+00:00
-- url     : https://prove2.me/submissions/bbd8385a-70e5-42c0-a12a-9b8d6fea089e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (M : Time → Ω → ℝ)
    (hM : StronglyAdapted F M)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ) :
    ∃ V : Time → Ω → ℝ, StronglyAdapted F V ∧
      ∀ᵐ w ∂P, ∀ a : Time, V a w = M (min (a : Mass) (θ w)).toNNReal w := by
  let σ (a : Time) (w : Ω) : Time := (min (a : Mass) (θ w)).toNNReal
  have hFin (a : Time) (w : Ω) : min (a : Mass) (θ w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hCap (a : Time) (w : Ω) : σ a w ≤ a := by
    exact ENNReal.coe_le_coe.mp (by rw [ENNReal.coe_toNNReal (hFin a w)]; exact min_le_left _ _)
  have hσ (a : Time) : Measurable[F a] (σ a) := by
    apply measurable_of_Iic
    intro t
    by_cases h : a ≤ t
    · have hU : σ a ⁻¹' Iic t = univ := eq_univ_of_forall (fun w => (hCap a w).trans h)
      rw [hU]
      exact MeasurableSet.univ
    · have H : σ a ⁻¹' Iic t = {w | θ w ≤ (t : Mass)} := by
        ext w
        change σ a w ≤ t ↔ _
        rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal (hFin a w),min_le_iff]
        simp only [ENNReal.coe_le_coe, h, false_or,mem_setOf_eq]
      rw [H]
      exact F.mono (le_of_not_ge h) _ (hθ t)
  let J (n : ℕ) (s : Time) : ℕ := Nat.ceil ((s : ℝ) * (2 : ℝ)^n)
  let d (n k : ℕ) : Time := (k : Time) / (2 : Time)^n
  let Y (a : Time) (n : ℕ) (w : Ω) := ENNReal.ofReal
    (Real.exp (M (min (d n (J n (σ a w))) a) w))
  have hY (a : Time) (n : ℕ) : Measurable[F a] (Y a n) := by
    letI : MeasurableSpace Ω := F a
    have hc : Measurable (fun w => J n (σ a w)) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp (hσ a)).mul_const _)
    have hD : Measurable (fun z : ℕ × Ω => M (min (d n z.1) a) z.2) :=
      measurable_from_prod_countable_right (fun k => by
        change Measurable (M (min (d n k) a))
        exact (hM (min (d n k) a)).measurable.mono (F.mono (min_le_right _ _)) le_rfl)
    have hp : Measurable (fun w : Ω => (J n (σ a w),w)) := hc.prodMk measurable_id
    have H := hD.comp hp
    change Measurable (fun w => M (min (d n (J n (σ a w))) a) w) at H
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp H)
  let V (a : Time) (w : Ω) := Real.log ((limsup (fun n => Y a n w) atTop).toReal)
  have hV (a : Time) : Measurable[F a] (V a) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (Measurable.limsup (hY a)))
  refine ⟨V,fun a => (hV a).stronglyMeasurable,?_⟩
  filter_upwards [hR] with w hw
  intro a
  let s := σ a w
  have hs : min s a = s := min_eq_left (hCap a w)
  have h0 := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s
  have h1 (n : ℕ) := AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal s n
  have hd : Tendsto (fun n : ℕ => min (d n (J n s)) a) atTop (𝓝[≥] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => le_min (h1 n) (hCap a w)⟩
    simpa only [hs] using h0.min (tendsto_const_nhds (x := a))
  have hEval := (hw s).tendsto.comp hd
  have hExp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp hEval)
  change Real.log ((limsup (fun n => Y a n w) atTop).toReal) = M s w
  rw [show (limsup (fun n => Y a n w) atTop) = ENNReal.ofReal (Real.exp (M s w)) from hExp.limsup_eq,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),Real.log_exp]
