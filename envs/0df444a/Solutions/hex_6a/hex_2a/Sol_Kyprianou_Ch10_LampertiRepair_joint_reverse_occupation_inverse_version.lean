-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.joint_reverse_occupation_inverse_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:51:38.717671+00:00
-- url     : https://prove2.me/submissions/ea6a68de-83a9-4015-9dba-420ba38e3414

import Theorems.hex_b6.hex_5e.Thm_Kyprianou_Ch10_Bridges_extended_clock_inverse_right_continuous
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-! Clock inversion adapted to extended-valued Chapter 10 clocks from
PaperLib/Probability/BranchingProcess/ContinuousState.lean, §4,
commit 91adefe6461210c45db016e24d90cbff62062886. The PaperLib
contributors' source is Apache-2.0. -/

open MeasureTheory
set_option maxHeartbeats 650000 in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Ω → Time → Mass) (θ : Mass → Ω → Mass)
    (hθ : ∀ a, Measurable (θ a))
    (hExact : ∀ᵐ w ∂P, ∀ a, θ a w = Clock.inverse (C w) a) :
    ∃ V : Time × Ω → Mass, Measurable V ∧
      ∀ᵐ w ∂P, ∀ t : Time, V (t,w) = Clock.inverse (C w) (t : Mass) := by
  let J (n : ℕ) (s : Time) : ℕ := Nat.ceil ((s : ℝ) * (2 : ℝ)^n)
  let d (n k : ℕ) : Time := (k : Time) / (2 : Time)^n
  let W (n : ℕ) (v : Time × Ω) := θ (d n (J n v.1) : Mass) v.2
  have hW (n : ℕ) : Measurable (W n) := by
    have hc : Measurable (J n) :=
      Nat.measurable_ceil.comp (NNReal.continuous_coe.measurable.mul_const _)
    have hD : Measurable (fun z : ℕ × Ω => θ (d n z.1 : Mass) z.2) :=
      measurable_from_prod_countable_right (fun k => hθ (d n k : Mass))
    have hp : Measurable (fun z : Time × Ω => (J n z.1,z.2)) :=
      (hc.comp measurable_fst).prodMk measurable_snd
    exact hD.comp hp
  let V (v : Time × Ω) := limsup (fun n => W n v) atTop
  refine ⟨V,Measurable.limsup hW,?_⟩
  filter_upwards [hExact] with w hw
  intro t
  have hd : Tendsto (fun n => (d n (J n t) : Mass)) atTop (𝓝[≥] (t : Mass)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact ENNReal.continuous_coe.continuousAt.tendsto.comp
        (AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t)
    · exact Eventually.of_forall fun n => ENNReal.coe_le_coe.mpr
        (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t n)
  have ht := ((Kyprianou.Ch10.Bridges.extended_clock_inverse_right_continuous (C w) (t : Mass)).tendsto.comp hd)
  change limsup (fun n => θ (d n (J n t) : Mass) w) atTop = _
  simp_rw [hw]
  exact ht.limsup_eq
