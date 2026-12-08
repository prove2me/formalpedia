-- Prove2me | solution 1 for Noba2018.Periodic.periodic_reserve_cadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:42:48.421815+00:00
-- url     : https://prove2.me/submissions/e2531cc7-4f3a-4d1c-87ae-6cbd91c8beba

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_0e.hex_a1.Thm_Noba2018_Periodic_strict_ruin_stopping_time_of_adapted
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Theorems.hex_4a.hex_78.Thm_AvramDividend_Classical_avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits
import Theorems.hex_ed.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem paid_general_left_limit {Ω : Type*} (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) (t : ℝ≥0) :
    Tendsto (fun s => paid T a s ω) (𝓝[<] t) (𝓝 (paidBefore T a t ω)) := by
  let k := count T t ω
  have hc := (count_path_geometry T ω hmono htop).1
  have hsum (s : ℝ≥0) (hst : s ≤ t) :
      paid T a s ω = ∑ n ∈ Finset.range k, if T n ω ≤ s then a n ω else 0 := by
    unfold paid
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp (h.trans hst))))
  have hpre :
      paidBefore T a t ω = ∑ n ∈ Finset.range k, if T n ω < t then a n ω else 0 := by
    unfold paidBefore
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp h.le)))
  have ht (n : ℕ) :
      Tendsto (fun s => if T n ω ≤ s then a n ω else 0) (𝓝[<] t)
        (𝓝 (if T n ω < t then a n ω else 0)) := by
    by_cases h : T n ω < t
    · rw [if_pos h]
      apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
      exact if_pos (show T n ω ≤ s from hs.le)
    · rw [if_neg h]
      apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
      exact if_neg (not_le_of_gt (hs.trans_le (le_of_not_gt h)))
  rw [hpre]
  apply (tendsto_congr' ?_).2 (tendsto_finset_sum _ (fun n _ => ht n))
  filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
  exact hsum s hs.le

theorem reserve_left_limit_predictable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (hD : Adapted 𝓕 (paid T a))
    (hClockCont : ∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t => L.X t ω) (T n ω)) :
    let V := fun t ω => Function.leftLim (reserve L x T a · ω) t
    IsStronglyPredictable 𝓕 V ∧ (∀ᵐ ω ∂P, ∀ n, V (T n ω) ω = available L x T a n ω) := by
  dsimp only
  let U := reserve L x T a
  have hU : StronglyAdapted 𝓕 U :=
    (show Adapted 𝓕 U from fun t => (measurable_const.add (L.adapted t)).sub (hD t)).stronglyAdapted
  have hpaid (ω : Ω) (t : ℝ≥0) :
      Tendsto (fun s => paid T a s ω) (𝓝[<] t) (𝓝 (paidBefore T a t ω)) :=
    paid_general_left_limit T a ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2 t
  have hUL (ω : Ω) (t : ℝ≥0) (ht : 0 < t) :
      ∃ l : ℝ, Tendsto (U · ω) (𝓝[<] t) (𝓝 l) := by
    obtain ⟨l,hl⟩ := L.leftLim ω t ht
    exact ⟨_,(tendsto_const_nhds.add hl).sub (hpaid ω t)⟩
  refine ⟨avram_wave3_04_strongAdapted_leftContinuous_predictable
    (avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits U hU hUL)
    (fun ω => avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits (U · ω) (hUL ω)),?_⟩
  filter_upwards [hClockCont] with ω hω
  intro n
  letI : (𝓝[<] (T n ω)).NeBot := nhdsLT_neBot_of_exists_lt
    ⟨0,(hT.2.2.1 ω).1.trans_le ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le n))⟩
  exact leftLim_eq_of_tendsto
    ((tendsto_const_nhds.add (hω n).continuousWithinAt).sub (hpaid ω (T n ω)))

theorem stopped_strict_band_path_bounds (U : ℝ≥0 → ℝ)
    (V : ℝ≥0 → ℝ) (hV : ∀ s > 0, Tendsto U (𝓝[<] s) (𝓝 (V s))) (R : ℝ) :
    let τ := ⨅ (s : ℝ≥0) (_ : U s < 0), (s : ℝ≥0∞)
    let σ := ⨅ (s : ℝ≥0) (_ : R < U s), (s : ℝ≥0∞)
    (∀ s : ℝ≥0, (s : ℝ≥0∞) < min τ σ → U s ∈ Icc 0 R) ∧
      (∀ s : ℝ≥0, 0 < s → (s : ℝ≥0∞) ≤ min τ σ → V s ∈ Icc 0 R) := by
  dsimp only
  let τ := ⨅ (s : ℝ≥0) (_ : U s < 0), (s : ℝ≥0∞)
  let σ := ⨅ (s : ℝ≥0) (_ : R < U s), (s : ℝ≥0∞)
  have hBand (s : ℝ≥0) (hs : (s : ℝ≥0∞) < min τ σ) : U s ∈ Icc 0 R := by
    refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · exact (not_le_of_gt (hs.trans_le (min_le_left _ _))) ((iInf_le _ s).trans (iInf_le _ h))
    · exact (not_le_of_gt (hs.trans_le (min_le_right _ _))) ((iInf_le _ s).trans (iInf_le _ h))
  refine ⟨hBand,fun s hs h => ?_⟩
  letI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  apply isClosed_Icc.mem_of_tendsto (hV s hs)
  filter_upwards [self_mem_nhdsWithin (a := s) (s := Iio s)] with t ht
  exact hBand t ((ENNReal.coe_lt_coe.2 ht).trans_le h)

theorem periodic_reserve_joint_and_available_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : ∀ i, Measurable (T i))
    (a : ℕ → Ω → ℝ) (ha : ∀ i, Measurable (a i))
    (hX : Measurable (Function.uncurry L.X)) :
    Measurable (Function.uncurry (reserve L x T a)) ∧
      ∀ i, Measurable (available L x T a i) := by
  have hp : Measurable (Function.uncurry (paid T a)) := by
    apply Measurable.tsum
    intro i
    exact ((ha i).comp measurable_snd).ite
      (measurableSet_le ((hT i).comp measurable_snd) measurable_fst) measurable_const
  have hpre : Measurable (Function.uncurry (paidBefore T a)) := by
    apply Measurable.tsum
    intro i
    exact ((ha i).comp measurable_snd).ite
      (measurableSet_lt ((hT i).comp measurable_snd) measurable_fst) measurable_const
  exact ⟨(measurable_const.add hX).sub hp, fun i =>
    ((measurable_const.add hX).sub hpre).comp ((hT i).prodMk measurable_id)⟩

theorem strict_upper_exit_stopping_time_of_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous] (U : ℝ≥0 → Ω → ℝ)
    (hU : Adapted F U)
    (hR : ∀ ω t, ContinuousWithinAt (U · ω) (Ici t) t) (R : ℝ) :
    IsStoppingTime F (fun ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)) := by
  have h := strict_ruin_stopping_time_of_adapted F (fun t ω => R-U t ω)
    (fun t => measurable_const.sub (hU t)) (fun ω t => continuousWithinAt_const.sub (hR ω t))
  have he : (fun ω => ⨅ (t : ℝ≥0) (_ : R-U t ω < 0), (t : ℝ≥0∞)) =
      (fun ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)) := by
    funext ω
    apply le_antisymm
    · refine le_iInf fun t => le_iInf fun ht => ?_
      exact (iInf_le _ t).trans (iInf_le _ (sub_neg.2 ht))
    · refine le_iInf fun t => le_iInf fun ht => ?_
      exact (iInf_le _ t).trans (iInf_le _ (sub_neg.1 ht))
  exact he ▸ h

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) :
    let U := reserve L x T a
    (∀ ω t, ContinuousWithinAt (U · ω) (Ici t) t) ∧
    (∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (Function.leftLim (U · ω) t))) := by
  dsimp only
  constructor
  · intro ω t
    have H := paid_path_geometry T a ω
      (hT.2.2.1 ω).1 (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
    exact (continuousWithinAt_const.add (L.rightCont ω t)).sub (H.1 t)
  · intro ω t ht
    obtain ⟨l,hl⟩ := L.leftLim ω t ht
    have hp := paid_general_left_limit T a ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2 t
    have H : Tendsto (reserve L x T a · ω) (𝓝[<] t)
        (𝓝 (x+l-paidBefore T a t ω)) := (tendsto_const_nhds.add hl).sub hp
    letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [leftLim_eq_of_tendsto H]
    exact H
