-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.bounded_history_represented_bad_rational_tails_are_null
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:24:52.365471+00:00
-- url     : https://prove2.me/submissions/07156c30-cac7-4b59-b001-f5334227883e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_33.hex_26.Thm_Kyprianou_Ch10_LampertiRepair_countable_history_maximal_positive_bound

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Topology

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (W : Time → Ω → ℝ) (Z : Ω → ℝ)
    (hW : StronglyAdapted F W) (hI : ∀ a, Integrable (W a) P) (hZI : Integrable Z P)
    (hRep : ∀ t : Time, ∀ A : Set Ω, MeasurableSet[F t] A →
      (∫ w in A, W t w ∂P) = ∫ w in A, Z w ∂P)
    (hL1 : Tendsto (fun n : ℕ => ∫ w, |Z w - W n w| ∂P) atTop (𝓝 0))
    (C : ℝ) (hC : ∀ᵐ w ∂P, ∀ t, ‖W t w‖ ≤ C) (hZC : ∀ᵐ w ∂P, ‖Z w‖ ≤ C)
    (δ : ℝ) (hδ : 0 < δ) :
    P {w | ∀ N : ℕ, ∃ r : ℚ, (N : Time) ≤ Real.toNNReal (r : ℝ) ∧
        2*δ ≤ |W (Real.toNNReal (r : ℝ)) w - Z w|} = 0 := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let v (r : ℚ) : Time := Real.toNNReal r
  let E : Set Ω := {w | ∀ N : ℕ, ∃ r : ℚ, (N : Time) ≤ v r ∧ 2*δ ≤ |W (v r) w-Z w|}
  let L : Mass := ENNReal.ofReal δ
  have H (N : ℕ) : L * P E ≤ ENNReal.ofReal (∫ w, |Z w-W N w| ∂P) * 3 := by
    let a : Time := N
    let τ (i : ℕ) := max a (v (q i))
    let D (t : Time) (w : Ω) := W t w-W a w
    let J (w : Ω) := Z w-W a w
    have hτ (i : ℕ) : a ≤ τ i := le_max_left _ _
    have hJ : Integrable J P := hZI.sub (hI a)
    have hJnorm : ∀ᵐ w ∂P, |J w| ≤ 2*C := by
      filter_upwards [hC,hZC] with w hw hz
      change |Z w-W a w| ≤ 2*C
      have hWn := hw a
      rw [Real.norm_eq_abs] at hWn hz
      linarith [abs_sub (Z w) (W a w)]
    have hD (t : Time) (ht : a ≤ t) : StronglyMeasurable[F t] (D t) :=
      (hW t).sub ((hW a).mono (F.mono ht))
    have hID (t : Time) : Integrable (D t) P := (hI t).sub (hI a)
    have hJD (t : Time) (_ : a ≤ t) (A : Set Ω) (hA : MeasurableSet[F t] A) :
        (∫ w in A, D t w ∂P) = ∫ w in A, J w ∂P := by
      change (∫ w in A, W t w-W a w ∂P) = ∫ w in A, Z w-W a w ∂P
      rw [integral_sub (hI t).integrableOn (hI a).integrableOn,
        integral_sub hZI.integrableOn (hI a).integrableOn,hRep t A hA]
    have hPlus := Kyprianou.Ch10.LampertiRepair.countable_history_maximal_positive_bound P F a τ hτ D J hD hID hJ hJD (2*C) hJnorm δ hδ.le
    have hMinus := Kyprianou.Ch10.LampertiRepair.countable_history_maximal_positive_bound P F a τ hτ
      (fun t w => -D t w) (fun w => -J w) (fun t ht => (hD t ht).neg)
      (fun t => (hID t).neg) hJ.neg
      (fun t ht A hA => by simp only [integral_neg,hJD t ht A hA])
      (2*C) (by simpa only [abs_neg] using hJnorm) δ hδ.le
    let P₁ := ⋃ i, {w | δ ≤ D (τ i) w}
    let P₂ := ⋃ i, {w | δ ≤ -D (τ i) w}
    let P₃ := {w | δ ≤ |J w|}
    have hMinus' : L * P P₂ ≤ ENNReal.ofReal (∫ w, |J w| ∂P) := by
      simpa only [abs_neg] using hMinus
    have hRef : L * P P₃ ≤ ENNReal.ofReal (∫ w, |J w| ∂P) := by
      have hd := mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp_aemeasurable
         hJ.abs.aestronglyMeasurable.aemeasurable) (ENNReal.ofReal δ)
      simp only [Function.comp_def] at hd
      rw [← ofReal_integral_eq_lintegral_ofReal hJ.abs (ae_of_all _ (fun w => abs_nonneg (J w)))] at hd
      simpa only [Function.comp_def,ENNReal.ofReal_le_ofReal_iff (abs_nonneg _),P₃,L] using hd
    have hSub : E ⊆ (P₁ ∪ P₂) ∪ P₃ := by
      intro w hw
      obtain ⟨r,hr,hε⟩ := hw N
      obtain ⟨i,hi⟩ := hq r
      have hEq : τ i = v r := by dsimp [τ]; rw [hi, max_eq_right (show a ≤ v r from hr)]
      by_cases hj : δ ≤ |J w|
      · exact Or.inr hj
      · have ht : δ ≤ |D (τ i) w| := by
          have HH := abs_sub_le (W (v r) w) (W a w) (Z w)
          rw [abs_sub_comm (W a w) (Z w)] at HH
          change |W (v r) w-Z w| ≤ |W (v r) w-W a w|+|J w| at HH
          rw [← hEq] at HH
          change 2*δ ≤ |W (v r) w-Z w| at hε
          rw [← hEq] at hε
          change δ ≤ |W (τ i) w-W a w|
          linarith
        rcases le_abs.mp ht with hh|hh
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨i,hh⟩))
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hh⟩))
    calc
      _ ≤ L * (P P₁ + P P₂ + P P₃) :=
        mul_le_mul' le_rfl ((measure_mono hSub).trans
          ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)))
      _ = L * P P₁ + L * P P₂ + L * P P₃ := by rw [mul_add,mul_add]
      _ ≤ _ := by
        have hh := add_le_add (add_le_add hPlus hMinus') hRef
        simpa [J,a,add_assoc,two_mul,show (3:Mass) = 1+1+1 by norm_num,mul_add] using hh
  have hT : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ w, |Z w-W n w| ∂P)*3) atTop (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
    have H' := (ENNReal.continuous_const_mul (by norm_num : (3:Mass) ≠ ⊤)).continuousAt.tendsto.comp H
    simpa [Function.comp_def,mul_comm] using H'
  have hZero : L * P E = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hT (Eventually.of_forall H)) bot_le
  exact (mul_eq_zero.mp hZero).resolve_left (ENNReal.ofReal_pos.mpr hδ).ne'
