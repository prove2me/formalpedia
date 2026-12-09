-- Prove2me | solution 1 for Kyprianou.Ch05.renewalNonexplosion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:16:59.546209+00:00
-- url     : https://prove2.me/submissions/866a748f-b2bd-40f0-b20b-6b7e0d664caf

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05 in
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat -> Omega -> Real) (F : Measure Real)
    (hRenewal : IsRenewalEpochProcess P Z F)
    (x : Real) (hx : 0 <= x) :
    P {omega : Omega | nextRenewalIndex Z x omega = 0} = 0 := by
  obtain ⟨hZm, hZF, hF0, hF1, hrect⟩ := hRenewal
  have hTm : ∀ n, Measurable (renewalEpoch Z n) := by
    intro n
    unfold renewalEpoch
    exact Finset.measurable_sum _ (fun k _ => hZm k)
  have hTsucc : ∀ n ω, renewalEpoch Z (n+1) ω = renewalEpoch Z n ω + Z n ω := by
    intro n ω; simp [renewalEpoch, Finset.sum_range_succ]
  have hFprob : IsProbabilityMeasure F := by
    rw [← hZF 0]; exact Measure.isProbabilityMeasure_map (hZm 0).aemeasurable
  -- independence of T_n and Z_n
  have hind : ∀ n, IndepFun (renewalEpoch Z n) (Z n) P := by
    intro n
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have h1 := hrect n A B hA hB
    have h2 : P (Z n ⁻¹' B) = F B := by
      rw [← hZF n, Measure.map_apply (hZm n) hB]
    rw [h2]
    exact h1
  -- Laplace transform
  set φ : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂F with hφ
  have hEZ : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (-Z n ω)) ∂P = φ := by
    intro n
    rw [hφ, ← hZF n, lintegral_map (by fun_prop) (hZm n)]
  have hLap : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (-renewalEpoch Z n ω)) ∂P = φ ^ n := by
    intro n
    induction n with
    | zero => simp [renewalEpoch]
    | succ n ih =>
      have heq : (fun ω => ENNReal.ofReal (Real.exp (-renewalEpoch Z (n+1) ω))) =
          (fun ω => ENNReal.ofReal (Real.exp (-renewalEpoch Z n ω))) *
            (fun ω => ENNReal.ofReal (Real.exp (-Z n ω))) := by
        ext ω
        simp only [Pi.mul_apply, hTsucc, neg_add, Real.exp_add]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hmeas : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-r))) := by fun_prop
      have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hmeas.comp (hTm n)) (hmeas.comp (hZm n)) ((hind n).comp hmeas hmeas)
      rw [heq]
      refine this.trans ?_
      simp only [Function.comp_def]
      rw [ih, hEZ n, pow_succ]
  -- φ < 1
  have hpos : ∃ ε > (0:ℝ), F (Set.Ici ε) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hIoi : F (Set.Ioi 0) = 0 := by
      have : Set.Ioi (0:ℝ) = ⋃ k : ℕ, Set.Ici (1/((k:ℝ)+1)) := by
        ext z; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]; constructor
        · intro hz
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hz
          exact ⟨k, hk.le⟩
        · rintro ⟨k, hk⟩; exact lt_of_lt_of_le (by positivity) hk
      rw [this]
      exact measure_iUnion_null fun k => hcon _ (by positivity)
    apply hF1
    have hu : (Set.univ : Set ℝ) = Set.Iio 0 ∪ {0} ∪ Set.Ioi 0 := by
      ext z; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff,
        Set.mem_Ioi, true_iff]
      rcases lt_trichotomy z 0 with h | h | h <;> simp [h]
    have h1 : F Set.univ ≤ F {0} := by
      rw [hu]
      calc F (Set.Iio 0 ∪ {0} ∪ Set.Ioi 0) ≤ F (Set.Iio 0 ∪ {0}) + F (Set.Ioi 0) :=
            measure_union_le _ _
        _ ≤ F (Set.Iio 0) + F {0} + F (Set.Ioi 0) := by gcongr; exact measure_union_le _ _
        _ = F {0} := by rw [hF0, hIoi]; simp
    exact le_antisymm prob_le_one (by simpa using h1)
  obtain ⟨ε, hε, hFε⟩ := hpos
  set c : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-ε)) with hc
  have hcpos : c ≠ 0 := by
    rw [hc, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos, Real.exp_lt_one_iff]; linarith
  have hsum : φ + c * F (Set.Ici ε) ≤ 1 := by
    rw [← lintegral_indicator_const measurableSet_Ici, hφ,
      ← lintegral_add_right _ (measurable_const.indicator measurableSet_Ici)]
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (-z)) + (Set.Ici ε).indicator (fun _ => c) z ∂F
        ≤ ∫⁻ _, 1 ∂F := by
          apply lintegral_mono_ae
          have : ∀ᵐ z ∂F, z ∈ (Set.Iio (0:ℝ))ᶜ := by
            rw [ae_iff]
            have : {a : ℝ | ¬ a ∈ (Set.Iio (0:ℝ))ᶜ} = Set.Iio 0 := by ext a; simp
            rw [this]; exact hF0
          filter_upwards [this] with z hz
          simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt] at hz
          by_cases hzε : z ∈ Set.Ici ε
          · rw [Set.indicator_of_mem hzε, hc, ← ENNReal.ofReal_add (Real.exp_pos _).le
              (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith), ← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have : Real.exp (-z) ≤ Real.exp (-ε) := Real.exp_le_exp.2 (by simp at hzε; linarith)
            linarith
          · rw [Set.indicator_of_notMem hzε, add_zero, ← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.exp_le_one_iff]; linarith
      _ = 1 := by simp
  have hφtop : φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hsum)
  have hφ1 : φ < 1 :=
    lt_of_lt_of_le (ENNReal.lt_add_right hφtop (mul_ne_zero hcpos hFε)) hsum
  -- the bad event is contained in every {T_n ≤ x}
  set S := {omega : Omega | nextRenewalIndex Z x omega = 0} with hS
  have hsub : ∀ n, 0 < n → S ⊆ {ω | renewalEpoch Z n ω ≤ x} := by
    intro n hn ω hω
    simp only [hS, Set.mem_setOf_eq, nextRenewalIndex] at hω
    simp only [Set.mem_setOf_eq]
    by_contra hlt
    push_neg at hlt
    have hne : ({m : ℕ | 0 < m ∧ x < renewalEpoch Z m ω} : Set ℕ).Nonempty := ⟨n, hn, hlt⟩
    have := Nat.sInf_mem hne
    rw [hω] at this
    exact lt_irrefl 0 this.1
  -- Markov bound
  have hbound : ∀ n, 0 < n → P S * ENNReal.ofReal (Real.exp (-x)) ≤ φ ^ n := by
    intro n hn
    rw [← hLap n, mul_comm]
    calc ENNReal.ofReal (Real.exp (-x)) * P S
        ≤ ENNReal.ofReal (Real.exp (-x)) *
            P {ω | ENNReal.ofReal (Real.exp (-x)) ≤ ENNReal.ofReal (Real.exp (-renewalEpoch Z n ω))} := by
          gcongr
          intro ω hω
          have := hsub n hn hω
          simp only [Set.mem_setOf_eq] at this ⊢
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
      _ ≤ _ := mul_meas_ge_le_lintegral₀ (by fun_prop) _
  have hlim : Tendsto (fun n : ℕ => φ ^ (n+1)) atTop (nhds 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hφ1).comp (tendsto_add_atTop_nat 1)
  have h0 : P S * ENNReal.ofReal (Real.exp (-x)) ≤ 0 :=
    ge_of_tendsto' hlim (fun n => hbound (n+1) (Nat.succ_pos n))
  have hexp : ENNReal.ofReal (Real.exp (-x)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  rcases mul_eq_zero.1 (le_antisymm h0 (zero_le)) with h | h
  · exact h
  · exact absurd h hexp
