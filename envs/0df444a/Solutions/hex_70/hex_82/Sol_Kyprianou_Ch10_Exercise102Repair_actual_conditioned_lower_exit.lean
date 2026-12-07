-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.actual_conditioned_lower_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:24:09.803289+00:00
-- url     : https://prove2.me/submissions/4725ea68-9f80-4223-98ca-b2e8158cdddb

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_13.hex_30.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_upper_approximation
import Theorems.hex_8d.hex_2a.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_clock_slice_measurable
import Theorems.hex_c9.hex_5f.Thm_Kyprianou_Ch10_Bridges_levy_density_right_limit
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
import Theorems.hex_ec.hex_e9.Thm_Kyprianou_Ch10_Exercise102Repair_shifted_dyadic_antitone
import Theorems.hex_46.hex_30.Thm_Kyprianou_Ch10_Exercise102Repair_strict_exit_exhaustion_by_upper_observations
import Theorems.hex_3f.hex_9c.Thm_Kyprianou_Ch10_Exercise102Repair_bounded_stopped_history_slices
import Theorems.hex_e3.hex_e5.Thm_Kyprianou_Ch10_Exercise102Repair_strict_passage_cutoff_natural_past
import Theorems.hex_86.hex_c6.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_lower_exit_weight

open MeasureTheory Set Filter
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow IsLevyConditioning)
open scoped NNReal ENNReal Function Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (y z : ℝ) (hy0 : 0 ≤ y) (hyx : y < (x : ℝ))
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) :
    MeasurableSet {w | firstBelow X y w < firstAbove X z w} ∧
      C.tilted {w | firstBelow X y w < firstAbove X z w} =
      ENNReal.ofReal (y/(x : ℝ)) * X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} := by
  let L := firstBelow X y
  let U := firstAbove X z
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  let Q := C.tilted
  let k (n : ℕ) (w : Ω) := Nat.ceil ((L w).toNNReal * (2 : Time)^n)
  let s (n j : ℕ) : Time := ((j : Time)+1)/(2 : Time)^n
  let r (n : ℕ) (w : Ω) := s n (k n w)
  let A (n : ℕ) := {w | L w ≠ ⊤ ∧ (r n w : Mass) ≤ U w ∧ X.path (r n w) w ≤ z}
  let D (n j : ℕ) := levyDensity X x (s n j)
  let E (n j : ℕ) := A n ∩ {w | k n w = j}
  let F := levyNaturalPast X
  have hp := Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X
  have hs (n j : ℕ) : 0 < s n j := by dsimp [s]; positivity
  have hGt (n : ℕ) (w : Ω) (hL : L w ≠ ⊤) : L w < (r n w : Mass) := by
    rw [← ENNReal.coe_toNNReal hL,ENNReal.coe_lt_coe]
    change (L w).toNNReal < (((k n w : ℕ) : Time)+1)/(2 : Time)^n
    exact (lt_div_iff₀ (by positivity)).2 ((Nat.le_ceil _).trans_lt (lt_add_one _))
  have hLim (w : Ω) : Tendsto (fun n => r n w) atTop (nhds (L w).toNNReal) :=
    (Kyprianou.Ch10.Bridges.shifted_dyadic_upper_approximation (L w).toNNReal).2
  obtain ⟨hA,hUnion⟩ := Kyprianou.Ch10.Exercise102Repair.strict_exit_exhaustion_by_upper_observations X.path z L r
    (fun w => Kyprianou.Ch10.Exercise102Repair.shifted_dyadic_antitone (L w).toNNReal) hGt (fun w _ => hLim w)
  change Monotone A at hA
  change (⋃ n, A n) = {w | L w < U w} at hUnion
  have hLcut (t : Time) : MeasurableSet[F t] {w | L w < (t : Mass)} :=
    Kyprianou.Ch10.Exercise102Repair.strict_passage_cutoff_natural_past X hX (Iio y) isOpen_Iio t
  have hUcut (t : Time) : MeasurableSet[F t] {w | U w < (t : Mass)} :=
    Kyprianou.Ch10.Exercise102Repair.strict_passage_cutoff_natural_past X hX (Ioi z) isOpen_Ioi t
  have hHist (n j : ℕ) : MeasurableSet[F (s n j)] (E n j) := by
    have H := Kyprianou.Ch10.Bridges.shifted_dyadic_clock_slice_measurable F hp.1 L hLcut (s n j) n j
    have hB : MeasurableSet[F (s n j)] {w | (s n j : Mass) ≤ U w} := by
      have hEe : {w | (s n j : Mass) ≤ U w} = {w | U w < (s n j : Mass)}ᶜ := by
        ext w
        change (s n j : Mass) ≤ U w ↔ ¬ U w < (s n j : Mass)
        exact not_lt.symm
      rw [hEe]
      exact (hUcut (s n j)).compl
    have hZ : MeasurableSet[F (s n j)] {w | X.path (s n j) w ≤ z} :=
      hp.2.2 _ _ le_rfl measurableSet_Iic
    have hEq : E n j = ({w | L w ≤ (s n j : Mass)} ∩ {w | k n w = j}) ∩
        ({w | (s n j : Mass) ≤ U w} ∩ {w | X.path (s n j) w ≤ z}) := by
      ext w
      constructor
      · rintro ⟨⟨hL,hU,hZ'⟩,hj⟩
        have hK : k n w = j := hj
        have he : r n w = s n j := by simp [r,hK]
        exact ⟨⟨by simpa only [he,Set.mem_ofPred_eq] using (hGt n w hL).le,hj⟩,
          by simpa only [he,Set.mem_ofPred_eq] using hU,by simpa only [he,Set.mem_ofPred_eq] using hZ'⟩
      · rintro ⟨⟨hL,hj⟩,hU,hZ'⟩
        have hK : k n w = j := hj
        have he : r n w = s n j := by simp [r,hK]
        exact ⟨⟨ne_top_of_le_ne_top ENNReal.coe_ne_top hL,
          by simpa only [he,Set.mem_ofPred_eq] using hU,by simpa only [he,Set.mem_ofPred_eq] using hZ'⟩,hj⟩
    exact hEq ▸ (H.inter (hB.inter hZ))
  have hE (n j : ℕ) : MeasurableSet (E n j) := hp.2.1 (s n j) _ (hHist n j)
  have hQ (n j : ℕ) : Q (E n j) = ∫⁻ w in E n j, D n j w ∂P :=
    hC.2.2 _ _ (hs n j) (by rw [hC.2.1]; exact hHist n j)
  let K := ENNReal.ofReal (z/(x : ℝ))
  have hBound (n : ℕ) (w : Ω) (hw : w ∈ A n) : D n (k n w) w ≤ K := by
    unfold D levyDensity
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hw.2.2 x.coe_nonneg)
    · exact zero_le
  have hStart : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) := by
    have hMeas : MeasurableSet {w | X.path 0 w = (x : ℝ)} :=
      measurableSet_eq_fun (X.coordinate_measurable _) measurable_const
    exact (ae_mem_iff_measure_eq hMeas.nullMeasurableSet).mpr
      ((X.initial (x : ℝ)).trans (measure_univ (μ := P)).symm)
  have hDlim : ∀ᵐ w ∂P, w ∈ (⋃ n, A n) →
       Tendsto (fun n => D n (k n w) w) atTop (nhds (ENNReal.ofReal (y/(x : ℝ)))) := by
    filter_upwards [hStart] with w hw hA'
    have hL : L w ≠ ⊤ := ne_top_of_lt (by rwa [hUnion] at hA')
    have hLw := Kyprianou.Ch10.Bridges.levy_density_right_limit X hX x (L w).toNNReal w
      (fun n => r n w) (hLim w) (fun n =>
        (ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_toNNReal hL] using (hGt n w hL).le)))
    rw [Kyprianou.Ch10.Exercise102Repair.conditioned_lower_exit_weight X hX x y hy0 hyx w hw hL] at hLw
    exact hLw
  have hOut := Kyprianou.Ch10.Exercise102Repair.bounded_stopped_history_slices P Q A hA k D (fun _ => ENNReal.ofReal (y/(x : ℝ)))
    (fun n j => (Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable X hX x (s n j)).1)
    hE hQ K ENNReal.ofReal_ne_top hBound hDlim
  rw [hUnion,lintegral_const,Measure.restrict_apply_univ] at hOut
  have hMeas (n : ℕ) : MeasurableSet (A n) := by
    have e : (⋃ j, E n j) = A n := by
      ext w
      exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,fun h => mem_iUnion.mpr ⟨k n w,h,rfl⟩⟩
    exact e ▸ MeasurableSet.iUnion (hE n)
  exact ⟨hUnion ▸ MeasurableSet.iUnion hMeas,hOut⟩
