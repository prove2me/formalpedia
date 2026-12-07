-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_csbp_cannot_jump_away_from_zero_left_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:50:01.996919+00:00
-- url     : https://prove2.me/submissions/5ff77db3-5e83-4623-b409-3f8f80499aec

import Theorems.hex_1d.hex_bb.Thm_Kyprianou_Ch10_LampertiRepair_countable_population_low_then_high_bound
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x, ∀ t : Time, 0 < t →
      Tendsto (fun s : Time => Y.process s w) (𝓝[<] t) (𝓝 (0 : Mass)) →
      Y.process t w = 0 := by
  obtain ⟨u,hu,hLap⟩ := hID
  obtain ⟨η,hη,hBounds⟩ : ∃ η : Time, 0 < η ∧ ∀ s : Time, s ≤ η →
      (1/2 : Time) ≤ (u s 1).toNNReal ∧ (u s 1).toNNReal ≤ 2 := by
    have H := (hu.2 0 le_rfl 1).2.continuousWithinAt
    rw [ContinuousWithinAt,hu.1 1] at H
    have H' : (fun t : ℝ => u t 1) ⁻¹' Ioo (1/2 : ℝ) 2 ∈ 𝓝[≥] 0 :=
      H (Ioo_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨r, hr, hR⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp H'
    have hrpos : (0 : ℝ) < r := hr
    let η := (r/2).toNNReal
    have hηr : (η : ℝ) = r/2 := Real.coe_toNNReal _ (by positivity)
    refine ⟨η,Real.toNNReal_pos.mpr (by positivity),?_⟩
    intro s hs
    have hsR : (s : ℝ) < r := (NNReal.coe_le_coe.mpr hs).trans_lt (by rw [hηr]; linarith)
    have hs' := hR ⟨s.coe_nonneg,hsR⟩
    have hp : (1/2 : ℝ) < u s 1 := hs'.1
    have hq : u s 1 < 2 := hs'.2
    have hs0 : 0 ≤ u s 1 := (hu.2 s s.coe_nonneg 1).1
    refine ⟨NNReal.coe_le_coe.mp ?_, NNReal.coe_le_coe.mp ?_⟩
    · rw [Real.coe_toNNReal _ hs0]
      exact_mod_cast hp.le
    · rw [Real.coe_toNNReal _ hs0]
      exact_mod_cast hq.le
  obtain ⟨Q,hQ⟩ := exists_surjective_nat ℚ
  let v (q : ℚ) : Time := Real.toNNReal q
  let τ (U : Time) (n : ℕ) := min U (max (U-η) (v (Q n)))
  have htU (U : Time) (n : ℕ) : τ U n ≤ U := min_le_left _ _
  have htL (U : Time) (n : ℕ) : U-η ≤ τ U n := le_min tsub_le_self (le_max_left _ _)
  have htDiff (U : Time) (n : ℕ) : U-τ U n ≤ η := tsub_le_iff_right.mpr (tsub_le_iff_right.mp (htL U n) |>.trans_eq (add_comm _ _))
  have hCover (U : Time) (q : ℚ) (hl : U-η ≤ v q) (hr : v q ≤ U) : ∃ n, τ U n = v q := by
    obtain ⟨n,hn⟩ := hQ q
    exact ⟨n,by simp [τ,hn,max_eq_right hl,min_eq_right hr]⟩
  let e (j : ℕ) : Time := 1/(j+1 : Time)
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  let B (U a : Time) (j : ℕ) := {w | ∃ i k : ℕ, τ U k < τ U i ∧
    Y.process (τ U k) w ≤ (e j : Mass) ∧ (a : Mass) ≤ Y.process (τ U i) w}
  let E (p : ℚ × ℚ) : Set Ω := {w | 0 < v p.2 ∧ w ∈ ⋂ j, B (v p.1) (v p.2) j}
  have hE (p : ℚ × ℚ) : Y.law x (E p) = 0 := by
    by_cases h : 0 < v p.2
    · let c := ENNReal.ofReal (1-Real.exp (-(((v p.2 : Time) : ℝ)/2)))
      have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have H := NNReal.coe_pos.mpr h; linarith)))).ne'
      have hBnd (j : ℕ) : c * Y.law x (E p) ≤ ENNReal.ofReal (2*(e j : ℝ)) := by
        have hSub : E p ⊆ B (v p.1) (v p.2) j := fun _ hw => mem_iInter.mp hw.2 j
        refine (mul_le_mul' le_rfl (measure_mono hSub)).trans ?_
        exact Kyprianou.Ch10.LampertiRepair.countable_population_low_then_high_bound Y hB hM u hLap x (v p.1) (v p.2) (e j)
          (τ (v p.1)) (htU _) (fun i => hBounds _ (htDiff _ i))
      have hRate : Tendsto (fun j => ENNReal.ofReal (2*(e j : ℝ))) atTop (𝓝 0) := by
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        simpa [e,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
      have hzero : c * Y.law x (E p) = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hRate (Eventually.of_forall hBnd)) bot_le
      exact (mul_eq_zero.mp hzero).resolve_left hc
    · simp [E,h]
  have hOutside : ∀ᵐ w ∂Y.law x, ¬w ∈ ⋃ p, E p := by
    rw [ae_iff]
    simp only [not_not]
    change Y.law x (⋃ p, E p) = 0
    exact measure_iUnion_null hE
  filter_upwards [hOutside,hY x] with w hOut hw
  intro t ht hL
  by_contra hPos
  have hv : 0 < Y.process t w := pos_iff_ne_zero.mpr hPos
  obtain ⟨a,_,ha,hav⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hv
  obtain ⟨q,hq,hqu⟩ := exists_rat_btwn
    (NNReal.coe_lt_coe.mpr (lt_add_of_pos_right t hη) : (t : ℝ) < ((t+η : Time) : ℝ))
  have hq0 : 0 ≤ (q : ℝ) := t.coe_nonneg.trans hq.le
  let U := v q
  have hU1 : t < U := NNReal.coe_lt_coe.mp (by simpa only [U,v,Real.coe_toNNReal _ hq0] using hq)
  have hU2 : U-η < t := by
    have HH : U < t+η := NNReal.coe_lt_coe.mp (by simpa only [U,v,Real.coe_toNNReal _ hq0] using hqu)
    by_cases h : η ≤ U
    · exact (tsub_lt_iff_right h).mpr HH
    · rw [tsub_eq_zero_of_le (le_of_not_ge h)]
      exact ht
  have hRight : {s : Time | (v a : Mass) < Y.process s w} ∈ 𝓝[≥] t :=
    hw.1 t (Ioi_mem_nhds hav)
  obtain ⟨z,hz,hZ⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hRight
  obtain ⟨qhi,hhi,hhi'⟩ := exists_rat_btwn
    (NNReal.coe_lt_coe.mpr (lt_min hz hU1) : (t : ℝ) < ((min z U : Time) : ℝ))
  have hhi0 : 0 ≤ (qhi : ℝ) := t.coe_nonneg.trans hhi.le
  have hhit : t < v qhi := NNReal.coe_lt_coe.mp (by simpa only [v,Real.coe_toNNReal _ hhi0] using hhi)
  have hhiM : v qhi < min z U := NNReal.coe_lt_coe.mp (by simpa only [v,Real.coe_toNNReal _ hhi0] using hhi')
  obtain ⟨i,hi⟩ := hCover U qhi (hU2.le.trans hhit.le) (hhiM.le.trans (min_le_right _ _))
  apply hOut
  refine mem_iUnion.mpr ⟨(q,a),ENNReal.coe_lt_coe.mp ha,mem_iInter.mpr ?_⟩
  intro j
  have Hleft : {s : Time | Y.process s w < (e j : Mass)} ∈ 𝓝[<] t :=
    hL (Iio_mem_nhds (ENNReal.coe_pos.mpr (he j)))
  obtain ⟨r,hr,hR⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp Hleft
  obtain ⟨qlo,hlo,hlo'⟩ := exists_rat_btwn
    (NNReal.coe_lt_coe.mpr (max_lt hr hU2) : ((max r (U-η) : Time) : ℝ) < (t : ℝ))
  have hlo0 : 0 ≤ (qlo : ℝ) := NNReal.zero_le_coe.trans hlo.le
  have hloR : max r (U-η) < v qlo := NNReal.coe_lt_coe.mp (by simpa only [v,Real.coe_toNNReal _ hlo0] using hlo)
  have hlot : v qlo < t := NNReal.coe_lt_coe.mp (by simpa only [v,Real.coe_toNNReal _ hlo0] using hlo')
  obtain ⟨k,hk⟩ := hCover U qlo ((le_max_right _ _).trans hloR.le) (hlot.le.trans hU1.le)
  exact ⟨i,k,by rw [hi,hk]; exact hlot.trans hhit,
    by rw [hk]; exact (hR ⟨(le_max_left _ _).trans_lt hloR,hlot⟩).le,
    by rw [hi]; exact (hZ ⟨hhit.le,hhiM.trans_le (min_le_left _ _)⟩).le⟩
