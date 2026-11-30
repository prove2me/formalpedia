-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_validation_uniform_deviation_pi_sq_div_three
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:50:27.293496+00:00
-- url     : https://prove2.me/submissions/2e8ed8a6-221f-439b-84b1-91fa30184e15

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_7d.hex_1e.Thm_FoundationsML_ModelSelection_single_hypothesis_two_sided
import Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory

namespace FoundationsML.ModelSelection.P43PIAux

lemma compl_le_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {d : ℝ} (h : 1 - d ≤ (μ s).toReal) :
    μ sᶜ ≤ ENNReal.ofReal d := by
  rw [prob_compl_eq_one_sub hs]
  rw [← ENNReal.ofReal_toReal (a := 1 - μ s) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]; linarith

/-- Union bound with the exact value `ζ(2) = π²/6`. -/
lemma union_bound_zeta_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Set Ω)
    (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ k : ℕ, 1 ≤ k → μ (A k)ᶜ ≤ ENNReal.ofReal (a / (k : ℝ) ^ 2)) :
    μ (⋂ k : ℕ, A (k + 1))ᶜ ≤ ENNReal.ofReal (a * (Real.pi ^ 2 / 6)) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  have hsum' : Summable (fun n : ℕ => a * (1 / ((n : ℝ) + 1) ^ 2)) := h.summable.mul_left a
  rw [Set.compl_iInter]
  refine (measure_iUnion_le _).trans ?_
  calc ∑' k : ℕ, μ (A (k + 1))ᶜ ≤ ∑' k : ℕ, ENNReal.ofReal (a * (1 / ((k : ℝ) + 1) ^ 2)) := by
        apply ENNReal.tsum_le_tsum; intro k
        refine (hA (k + 1) (by omega)).trans (le_of_eq ?_)
        congr 1; push_cast; ring
    _ = ENNReal.ofReal (∑' k : ℕ, a * (1 / ((k : ℝ) + 1) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum').symm
    _ = ENNReal.ofReal (a * (Real.pi ^ 2 / 6)) := by
        rw [tsum_mul_left, h.tsum_eq]

end FoundationsML.ModelSelection.P43PIAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.P43PIAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (m m1 m2 : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm1 : (m1 : ℝ) = (1 - α) * m) (hm2 : (m2 : ℝ) = α * m) (hm2pos : 0 < m2)
    (g : (Fin m1 → X) → ℕ → (X → ℝ))
    (hg : ∀ S1 k x, g S1 k x = 1 ∨ g S1 k x = -1) (hg_meas : ∀ S1 k, Measurable (g S1 k))
    (ε : ℝ) (hε : 0 < ε) :
    1 - Real.pi ^ 2 / 3 * Real.exp (-2 * (α * m) * ε ^ 2) ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          |GeneralizationError D c (g p.1 k) - EmpiricalError p.2 c (g p.1 k)| ≤
            ε + Real.sqrt (Real.log k / (α * m))}).toReal := by
  rw [← hm2]
  set e := Real.exp (-2 * (m2 : ℝ) * ε ^ 2) with he
  have he0 : 0 < e := Real.exp_pos _
  set δ := Real.pi ^ 2 / 3 * e with hδdef
  set μ := Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
  set E := {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          |GeneralizationError D c (g p.1 k) - EmpiricalError p.2 c (g p.1 k)| ≤
            ε + Real.sqrt (Real.log k / m2)}
  by_cases hδ1 : δ < 1
  swap
  · push_neg at hδ1; linarith [ENNReal.toReal_nonneg (a := μ E)]
  have hm2r : (0 : ℝ) < m2 := by exact_mod_cast hm2pos
  have hpi6 : 6 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2e : 2 * e < 1 := by
    have : 2 * e < δ := by rw [hδdef]; nlinarith
    linarith
  have hsec : ∀ S1 : Fin m1 → X,
      ENNReal.ofReal (1 - δ) ≤ (Measure.pi (fun _ : Fin m2 => D)) (Prod.mk S1 ⁻¹' E) := by
    intro S1
    set ν := Measure.pi (fun _ : Fin m2 => D)
    set t : ℕ → ℝ := fun k => ε + Real.sqrt (Real.log k / m2) with ht
    set F : ℕ → Set (Fin m2 → X) := fun k => {S : Fin m2 → X |
        |EmpiricalError S c (g S1 k) - GeneralizationError D c (g S1 k)| ≤ t k} with hF
    have hFk : ∀ k : ℕ, 1 ≤ k → MeasurableSet (F k) ∧
        ν (F k)ᶜ ≤ ENNReal.ofReal ((2 * e) / (k : ℝ) ^ 2) := by
      intro k hk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk0 : (0 : ℝ) < k := by linarith
      have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk'
      have hq1 : 0 ≤ Real.log k / m2 := div_nonneg hlogk hm2r.le
      have s1 := Real.sq_sqrt hq1
      have r1 := Real.sqrt_nonneg (Real.log k / m2)
      have htk0 : 0 < t k := by simp only [ht]; positivity
      have hsq : 2 * m2 * ε ^ 2 + 2 * Real.log k ≤ 2 * m2 * t k ^ 2 := by
        have e1 : (m2 : ℝ) * (Real.log k / m2) = Real.log k := by field_simp
        have : 0 ≤ (m2 : ℝ) * (ε * Real.sqrt (Real.log k / m2)) := by positivity
        simp only [ht]; nlinarith
      set d := 2 * Real.exp (-(2 * m2 * t k ^ 2)) with hd
      have hd0 : 0 < d := by positivity
      have hd_le : d ≤ (2 * e) / (k : ℝ) ^ 2 := by
        have h1 : Real.exp (-(2 * m2 * t k ^ 2)) ≤
            Real.exp (-2 * (m2 : ℝ) * ε ^ 2 + -(2 * Real.log k)) :=
          Real.exp_le_exp.2 (by linarith)
        have e2 : Real.exp (-2 * (m2 : ℝ) * ε ^ 2 + -(2 * Real.log k)) = e / (k : ℝ) ^ 2 := by
          rw [Real.exp_add, Real.exp_neg,
            show 2 * Real.log k = Real.log ((k : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
            Real.exp_log (by positivity), he]
          field_simp
        rw [e2] at h1
        calc d = 2 * Real.exp (-(2 * m2 * t k ^ 2)) := hd
          _ ≤ 2 * (e / (k : ℝ) ^ 2) := by linarith
          _ = 2 * e / (k : ℝ) ^ 2 := by ring
      have hd1 : d < 1 := by
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have : 2 * e / (k : ℝ) ^ 2 ≤ 2 * e := div_le_self (by positivity) hk2
        linarith
      have hTS := single_hypothesis_two_sided D c hc hc_meas (g S1 k) (hg S1 k)
        (hg_meas S1 k) m2 hm2pos d hd0 hd1
      have hthr : Real.sqrt (Real.log (2 / d) / (2 * m2)) = t k := by
        have : 2 / d = Real.exp (2 * m2 * t k ^ 2) := by
          rw [hd, Real.exp_neg]; field_simp
        rw [this, Real.log_exp, show 2 * (m2 : ℝ) * t k ^ 2 / (2 * m2) = t k ^ 2 by field_simp]
        exact Real.sqrt_sq htk0.le
      rw [hthr] at hTS
      exact ⟨hTS.1, (compl_le_of_prob ν hTS.1 hTS.2).trans (ENNReal.ofReal_le_ofReal hd_le)⟩
    have hU := union_bound_zeta_two ν F (2 * e) (by positivity) (fun k hk => (hFk k hk).2)
    rw [show 2 * e * (Real.pi ^ 2 / 6) = δ by rw [hδdef]; ring] at hU
    have hprob := prob_ge_one_sub_of_compl_le ν _ δ (by positivity) hU
    have hfin : ν (Prod.mk S1 ⁻¹' E) ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine le_trans hprob (ENNReal.toReal_mono hfin (measure_mono ?_))
    intro S2 hS2 k hk
    have := Set.mem_iInter.1 hS2 (k - 1)
    rw [Nat.sub_add_cancel hk] at this
    simp only [hF, ht, Set.mem_setOf_eq] at this
    show |GeneralizationError D c (g S1 k) - EmpiricalError S2 c (g S1 k)| ≤
      ε + Real.sqrt (Real.log k / m2)
    rw [abs_sub_comm]; exact this
  have key := prod_measure_ge_of_sections (Measure.pi (fun _ : Fin m1 => D))
    (Measure.pi (fun _ : Fin m2 => D)) E _ hsec
  rw [measure_univ, mul_one] at key
  have hfin : μ E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key
