-- Prove2me | solution 1 for AddLogReg.ExpCrit.corollary_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:12:35.393735+00:00
-- url     : https://prove2.me/submissions/a16a8773-27cd-4370-a6a0-416d262ce3a6

import Definitions.hex_28.hex_7b.Def_AddLogReg_ExpCrit_Setting
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory AddLogReg.ExpCrit

theorem solution {X : Type*} [MeasurableSpace X] (ν : Measure (X × Bool))
    [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hopt : ∀ G : X → ℝ, Measurable G → J ν F ≤ J ν G) :
    ∀ᵐ x ∂ν.fst, wCondExp ν F (fun _ b => sgn b) x = 0 := by
  let A := fun x => condProb ν true x * Real.exp (-F x)
  let B := fun x => condProb ν false x * Real.exp (F x)
  have hm (b : Bool) : Measurable (condProb ν b) :=
    (ν.condKernel.measurable_coe (measurableSet_singleton b)).ennreal_toReal
  have hA : Measurable A := (hm true).mul hF.neg.exp
  have hB : Measurable B := (hm false).mul hF.exp
  have hAn (x : X) : 0 ≤ A x := mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hBn (x : X) : 0 ≤ B x := mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have ha (x : X) : 0 < A x + 1 := by linarith [hAn x]
  have hb (x : X) : 0 < B x + 1 := by linarith [hBn x]
  let G := fun x => F x + Real.log ((A x + 1) / (B x + 1))
  have hG : Measurable G := hF.add (((hA.add measurable_const).div (hB.add measurable_const)).log)
  have hcrit (x : X) (t : ℝ) : condCrit ν x t =
      condProb ν true x * Real.exp (-t) + condProb ν false x * Real.exp t := by
    unfold condCrit
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [sgn, smul_eq_mul, condProb, Measure.real]
  have hJ (H : X → ℝ) (hmH : Measurable H) : J ν H =
      ∫⁻ x, ENNReal.ofReal (condCrit ν x (H x)) ∂ν.fst := by
    let f := fun z : X × Bool => ENNReal.ofReal (Real.exp (-(sgn z.2 * H z.1)))
    have hf : Measurable f := (((measurable_of_finite sgn).comp measurable_snd).mul
      (hmH.comp measurable_fst)).neg.exp.ennreal_ofReal
    change (∫⁻ z, f z ∂ν) = _
    rw [← Measure.lintegral_condKernel hf]
    apply lintegral_congr
    intro x
    exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  have hgap (x : X) : condCrit ν x (F x) - condCrit ν x (G x) =
      (A x - B x)^2 / ((A x + 1) * (B x + 1)) := by
    rw [hcrit, hcrit]
    dsimp only [G]
    rw [neg_add, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _),
      Real.exp_log (div_pos (ha x) (hb x))]
    simp only [← mul_assoc]
    change A x + B x - (A x * ((A x + 1) / (B x + 1))⁻¹ +
      B x * ((A x + 1) / (B x + 1))) = _
    field_simp [(ha x).ne', (hb x).ne'] <;> ring
  have hle (x : X) : condCrit ν x (G x) ≤ condCrit ν x (F x) := by
    apply sub_nonneg.mp
    rw [hgap]
    exact div_nonneg (sq_nonneg _) (mul_pos (ha x) (hb x)).le
  have hfin : J ν F < ⊤ := by
    apply lt_of_le_of_lt (hopt (fun _ => 0) measurable_const)
    simp [J]
  have hmeas : Measurable (fun x => ENNReal.ofReal (condCrit ν x (F x))) := by
    simp only [hcrit]
    exact (hA.add hB).ennreal_ofReal
  have heq := ae_eq_of_ae_le_of_lintegral_le
    (μ := ν.fst) (f := fun x => ENNReal.ofReal (condCrit ν x (G x)))
    (g := fun x => ENNReal.ofReal (condCrit ν x (F x)))
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hle x))
    (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x))
      (hJ F hF ▸ hfin))) hmeas.aemeasurable
    (by rw [← hJ G hG, ← hJ F hF]; exact hopt G hG)
  filter_upwards [heq] with x hx
  have hn (t : ℝ) : 0 ≤ condCrit ν x t := integral_nonneg fun _ => (Real.exp_pos _).le
  have he : condCrit ν x (G x) = condCrit ν x (F x) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using congrArg ENNReal.toReal hx
  have hz := hgap x
  rw [he, sub_self] at hz
  have hsq := (div_eq_zero_iff.mp hz.symm).resolve_right (mul_pos (ha x) (hb x)).ne'
  have hab : A x = B x := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hsq)
  unfold wCondExp
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simpa [sgn, smul_eq_mul, Measure.real, condProb, A, B, ← sub_eq_add_neg] using sub_eq_zero.mpr hab
