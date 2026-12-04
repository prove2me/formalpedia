-- Prove2me | solution 1 for LEDPCount.lemma_2_17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:46:01.948952+00:00
-- url     : https://prove2.me/submissions/6f3c9bc7-5d60-45aa-8b1c-0a88164cb047

import Mathlib
import Definitions.hex_0d.hex_85.Def_LEDPCount_IsLocalRandomizer
import Definitions.hex_01.hex_f8.Def_LEDPCount_rr

open MeasureTheory ProbabilityTheory LEDPCount

lemma ledp217_map_eq (ε : ℝ) (b : Bool) :
    (rrBit ε b).map (debias ε) =
      ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac (debias ε b) +
        ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (debias ε (!b)) := by
  have hm : Measurable (debias ε) := measurable_of_countable _
  rw [rrBit, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm]

lemma ledp217_apply (ε : ℝ) (b : Bool) (T : Set Bool) :
    rrBit ε b T = ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) * T.indicator 1 b +
        ENNReal.ofReal (1 / (Real.exp ε + 1)) * T.indicator 1 (!b) := by
  simp [rrBit, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := T))]

lemma ledp217_dp (ε : ℝ) (hε : 0 < ε) (b : Bool) (T : Set Bool) :
    rrBit ε b T ≤ ENNReal.ofReal (Real.exp ε) * rrBit ε (!b) T := by
  rw [ledp217_apply, ledp217_apply, Bool.not_not]
  set E := Real.exp ε
  have hE : 1 ≤ E := Real.one_le_exp hε.le
  have hp : ENNReal.ofReal (E / (E + 1)) = ENNReal.ofReal E * ENNReal.ofReal (1 / (E + 1)) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
  have hE1 : (1 : ENNReal) ≤ ENNReal.ofReal E := by simpa using ENNReal.ofReal_le_ofReal hE
  set q := ENNReal.ofReal (1 / (E + 1))
  set Ee := ENNReal.ofReal E
  rw [hp, mul_add]
  have h1 : Ee * q * T.indicator 1 b ≤ Ee * (q * T.indicator 1 b) := by rw [mul_assoc]
  have h2 : q * T.indicator 1 (!b) ≤ Ee * (Ee * q * T.indicator 1 (!b)) := by
    calc q * T.indicator 1 (!b) = 1 * (1 * q * T.indicator 1 (!b)) := by simp
      _ ≤ Ee * (Ee * q * T.indicator 1 (!b)) := by gcongr
  calc Ee * q * T.indicator 1 b + q * T.indicator 1 (!b)
      ≤ Ee * (q * T.indicator 1 b) + Ee * (Ee * q * T.indicator 1 (!b)) := add_le_add h1 h2
    _ = _ := add_comm _ _

lemma ledp217_bounds (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-1) / ε ^ 2 ≤ Real.exp ε / (Real.exp ε - 1) ^ 2 ∧
      Real.exp ε / (Real.exp ε - 1) ^ 2 ≤ Real.exp 1 / ε ^ 2 := by
  have h1 : ε + 1 ≤ Real.exp ε := Real.add_one_le_exp ε
  have h2 : -ε + 1 ≤ Real.exp (-ε) := Real.add_one_le_exp (-ε)
  have hm : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp ε := Real.exp_pos ε
  have hd : 0 < Real.exp ε - 1 := by linarith
  have hup : Real.exp ε - 1 ≤ ε * Real.exp ε := by nlinarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε1
    have hm1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hsq : (Real.exp ε - 1) ^ 2 ≤ ε ^ 2 * Real.exp ε ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hd.le hup 2
    calc Real.exp (-1) * (Real.exp ε - 1) ^ 2 ≤ Real.exp (-1) * (ε ^ 2 * Real.exp ε ^ 2) := by
          gcongr
      _ = ε ^ 2 * Real.exp ε * (Real.exp (-1) * Real.exp ε) := by ring
      _ ≤ ε ^ 2 * Real.exp ε * (Real.exp (-1) * Real.exp 1) := by gcongr
      _ = Real.exp ε * ε ^ 2 := by rw [hm1]; ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε1
    have hsq : ε ^ 2 ≤ (Real.exp ε - 1) ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
    calc Real.exp ε * ε ^ 2 ≤ Real.exp 1 * ε ^ 2 := by gcongr
      _ ≤ Real.exp 1 * (Real.exp ε - 1) ^ 2 := by gcongr

theorem solution :
    (∀ ε : ℝ, 0 < ε →
      IsLocalRandomizer (fun a : Fin 1 → Bool => (rrBit ε (a 0)).map (debias ε)) ε ∧
      ∀ b : Bool,
        Integrable (fun x : ℝ => x) ((rrBit ε b).map (debias ε)) ∧
        ∫ x, x ∂((rrBit ε b).map (debias ε)) = (if b then 1 else 0) ∧
        evariance (fun x : ℝ => x) ((rrBit ε b).map (debias ε)) =
          ENNReal.ofReal (Real.exp ε / (Real.exp ε - 1) ^ 2)) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c₁ / ε ^ 2 ≤ Real.exp ε / (Real.exp ε - 1) ^ 2 ∧
      Real.exp ε / (Real.exp ε - 1) ^ 2 ≤ c₂ / ε ^ 2 := by
  refine ⟨fun ε hε => ⟨?_, fun b => ?_⟩,
    ⟨Real.exp (-1), Real.exp 1, Real.exp_pos _, Real.exp_pos _, ledp217_bounds⟩⟩
  · intro x x' hx S hS
    obtain ⟨i, hi, -⟩ := hx
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    have hx' : x' 0 = !(x 0) := by cases h : x 0 <;> cases h' : x' 0 <;> simp_all
    have hm : Measurable (debias ε) := measurable_of_countable _
    simp only [ENNReal.ofReal_zero, add_zero]
    rw [Measure.map_apply hm hS, Measure.map_apply hm hS, hx']
    exact ledp217_dp ε hε _ _
  · have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    have hd : Real.exp ε - 1 ≠ 0 := by linarith
    have hE1 : Real.exp ε + 1 ≠ 0 := by linarith
    have hint : Integrable (fun x : ℝ => x) ((rrBit ε b).map (debias ε)) := by
      rw [ledp217_map_eq]
      exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hmean : ∫ x, x ∂((rrBit ε b).map (debias ε)) = (if b then 1 else 0) := by
      rw [ledp217_map_eq, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      cases b <;> simp only [debias, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero, smul_eq_mul] <;> field_simp <;> ring
    refine ⟨hint, hmean, ?_⟩
    rw [evariance_eq_lintegral_ofReal, hmean, ledp217_map_eq, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    cases b <;> simp only [debias, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero] <;> field_simp <;> ring
