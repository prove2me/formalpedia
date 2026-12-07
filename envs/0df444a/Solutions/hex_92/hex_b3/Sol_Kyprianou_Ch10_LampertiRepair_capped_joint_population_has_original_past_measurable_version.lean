-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.capped_joint_population_has_original_past_measurable_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:25:09.357965+00:00
-- url     : https://prove2.me/submissions/40646cb7-d2ac-49f8-9d3a-156162e6dc9c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    ∃ H : Time → ℝ × Ω → Mass,
      (∀ r : Time, @Measurable (ℝ × Ω) Mass
         (@Prod.instMeasurableSpace ℝ Ω inferInstance (naturalPast Y r))
         inferInstance (H r)) ∧
      ∀ᵐ w ∂Y.law x, ∀ (r : Time) (s : ℝ), H r (s,w) = Y.process (min s.toNNReal r) w := by
  let J (n : ℕ) (s : ℝ) : ℕ := Nat.ceil ((s.toNNReal : ℝ) * (2 : ℝ)^n)
  let d (n k : ℕ) : Time := (k : Time) / (2 : Time)^n
  let Q (r : Time) (n : ℕ) (p : ℝ × Ω) := @CSBPRaw.process Ω m Y (min (d n (J n p.1)) r) p.2
  have hQ (r : Time) (n : ℕ) :
      @Measurable (ℝ × Ω) Mass (@Prod.instMeasurableSpace ℝ Ω inferInstance (naturalPast Y r)) inferInstance (Q r n) := by
    letI : MeasurableSpace Ω := @naturalPast Ω m Y r
    have hJ : Measurable (fun p : ℝ × Ω => J n p.1) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp measurable_fst)).mul_const _)
    have hD : Measurable (fun p : ℕ × Ω => @CSBPRaw.process Ω m Y (min (d n p.1) r) p.2) :=
      measurable_from_prod_countable_right (fun k => by
        change Measurable (@CSBPRaw.process Ω m Y (min (d n k) r))
        exact (@Kyprianou.Ch10.Grey.population_natural_past Ω m Y).2.2 _ r (min_le_right _ _))
    have hp : Measurable (fun p : ℝ × Ω => (J n p.1,p.2)) :=
      hJ.prodMk (measurable_snd : Measurable (Prod.snd : ℝ × Ω → Ω))
    have hm := hD.comp hp
    change Measurable (Q r n) at hm
    exact hm
  let H := fun (r : Time) (p : ℝ × Ω) => limsup (fun n : ℕ => Q r n p) atTop
  refine ⟨H, fun r => Measurable.limsup (hQ r), ?_⟩
  filter_upwards [hY x] with w hw
  intro r s
  let t := s.toNNReal
  have h0 := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t
  have h1 (n : ℕ) := AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t n
  have ht : Tendsto (fun n : ℕ => min (d n (J n s)) r) atTop (𝓝[≥] (min t r)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0.min tendsto_const_nhds,
      Eventually.of_forall (fun n => min_le_min_right r (h1 n))⟩
  simpa only [H,Q,Function.comp_def,t] using ((hw.1 (min t r)).comp ht).limsup_eq
