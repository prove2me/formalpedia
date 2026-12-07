-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.actual_total_progeny_aemeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:46:32.085391+00:00
-- url     : https://prove2.me/submissions/fde5dae3-425a-47d9-a7e6-4a8c24685321

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    AEMeasurable (Progeny.total Y.process) (Y.law x) := by
  let J := fun (n : ℕ) (t : Time) => Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let d := fun (n k : ℕ) => (k : Time) / (2 : Time)^n
  let Q := fun (n : ℕ) (p : ℝ × Ω) => Y.process (d n (J n p.1.toNNReal)) p.2
  have hQ (n : ℕ) : Measurable (Q n) := by
    have hm : Measurable (fun p : ℝ × Ω => J n p.1.toNNReal) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp measurable_fst)).mul_const _)
    have hs : Measurable (fun p : ℕ × Ω => Y.process (d n p.1) p.2) :=
      measurable_from_prod_countable_right (fun k => Y.measurable_coordinate (d n k))
    exact hs.comp (hm.prodMk measurable_snd)
  let H := fun p : ℝ × Ω => limsup (fun n : ℕ => Q n p) atTop
  have hH : Measurable H := Measurable.limsup hQ
  let M := volume.restrict (Ici (0 : ℝ))
  have hm : Measurable (fun w => ∫⁻ s, H (s,w) ∂M) := hH.lintegral_prod_left'
  refine ⟨_,hm,?_⟩
  filter_upwards [hY x] with w hw
  unfold Progeny.total
  apply lintegral_congr
  intro s
  let t := s.toNNReal
  have ht : Tendsto (fun n : ℕ => d n (J n t)) atTop (nhdsWithin t (Ici t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t,
      Eventually.of_forall (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t)⟩
  have hh := (hw.1 t).comp ht
  exact (Tendsto.limsup_eq hh).symm
