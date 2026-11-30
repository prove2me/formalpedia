-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_per_class_event_pointwise_separable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:23.782902+00:00
-- url     : https://prove2.me/submissions/858b7782-c4b3-4811-b372-8517dc80d963

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_e4.hex_48.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_pointwise
import Theorems.hex_25.hex_4e.Thm_FoundationsML_ModelSelection_srm_union_bound_weight

open MeasureTheory

namespace FoundationsML.ModelSelection.PCEAux

lemma compl_le_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {d : ℝ} (h : 1 - d ≤ (μ s).toReal) :
    μ sᶜ ≤ ENNReal.ofReal d := by
  rw [prob_compl_eq_one_sub hs]
  rw [← ENNReal.ofReal_toReal (a := 1 - μ s) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]; linarith

end FoundationsML.ModelSelection.PCEAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.PCEAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          (ε / 2 + Real.sqrt (Real.log k / m))} ∧
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          (ε / 2 + Real.sqrt (Real.log k / m))}ᶜ ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set t := ε / 2 + Real.sqrt (Real.log k / m) with ht
  have htpos : 0 < t := by simp only [ht]; positivity
  set dk := Real.exp (-(2 * m * t ^ 2)) with hdk
  have hdk0 : 0 < dk := Real.exp_pos _
  have hdk1 : dk < 1 := by
    rw [hdk, Real.exp_lt_one_iff]
    have : 0 < 2 * (m : ℝ) * t ^ 2 := by positivity
    linarith
  have hdk_le : dk ≤ Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2 :=
    FoundationsML.ModelSelection.srm_union_bound_weight m hm k hk ε hε.le
  have hUD := FoundationsML.ModelSelection.binary_uniform_deviation_pointwise D c hc hc_meas
    H hHne hH hH_meas H0 hH0c hH0s hH0d m hm dk hdk0 hdk1
  have hsqrt : Real.sqrt (Real.log (1 / dk) / (2 * m)) = t := by
    rw [hdk, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
    rw [show 2 * (m : ℝ) * t ^ 2 / (2 * m) = t ^ 2 by field_simp]
    exact Real.sqrt_sq htpos.le
  rw [hsqrt] at hUD
  exact ⟨hUD.1, (compl_le_of_prob μ hUD.1 hUD.2).trans (ENNReal.ofReal_le_ofReal hdk_le)⟩
