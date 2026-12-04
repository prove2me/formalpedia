-- Prove2me | solution 1 for Kyprianou.Ch07.unitBandCentringMeasurePropertiesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T15:44:52.070594+00:00
-- url     : https://prove2.me/submissions/0947a390-293f-43c0-82b9-431eef7db584

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- Restrict a Lévy measure to the closed unit band and add finite endpoint
masses so that its uncompensated large-jump mean cancels the given drift. -/
theorem solution (Pi : Measure ℝ) (b : ℝ) (hPi : ProbabilityTheory.IsLevyMeasure Pi) :
    ∃ (Kp Kn : NNReal),
      let nu := Pi.restrict (Icc (-1) 1) + (Kp:ENNReal) • Measure.dirac 1 +
        (Kn:ENNReal) • Measure.dirac (-1)
      ProbabilityTheory.IsLevyMeasure nu ∧
      nu.restrict {x : ℝ | |x| < 1} = Pi.restrict {x : ℝ | |x| < 1} ∧
      nu (Icc (-1) 1)ᶜ = 0 ∧
      IntegrableOn (fun x : ℝ => x) {x : ℝ | 1 ≤ |x|} nu ∧
      b + (∫ x in {x : ℝ | 1 ≤ |x|}, x ∂nu) = 0 := by
  classical
  let B : Set ℝ := Icc (-1) 1
  let S : Set ℝ := {x | |x| < 1}
  let A : Set ℝ := {x | 1 ≤ |x|}
  let M := Pi.restrict B
  have hB : MeasurableSet B := measurableSet_Icc
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  have hS : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
  have hSB : S ⊆ B := by
    intro x hx
    exact ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩
  have hAfin : Pi A < ⊤ := by
    have hle : Pi A ≤ ∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
      calc
        Pi A = ∫⁻ x in A, (1:ENNReal) ∂Pi := by simp
        _ = ∫⁻ x in A, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          have hx' : 1 ≤ |x| := hx
          have hs : 1 ≤ x^2 := by nlinarith [sq_abs x]
          simp [min_eq_left hs]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    exact hle.trans_lt hPi.2
  haveI : IsFiniteMeasure (M.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Measure.restrict_le_self (s:=B) (μ:=Pi) A).trans_lt hAfin⟩
  have hBound : ∀ᵐ x ∂(M.restrict A), |x| ≤ 1 := by
    have hh : ∀ᵐ x ∂M, x ∈ B := ae_restrict_mem hB
    filter_upwards [ae_mono Measure.restrict_le_self hh] with x hx
    exact abs_le.mpr hx
  have hMi : Integrable (fun x : ℝ => x) (M.restrict A) := by
    apply (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [hBound] with x hx
    simpa [Real.norm_eq_abs] using hx
  let m := b + ∫ x in A,x ∂M
  let Kp := (-m).toNNReal
  let Kn := m.toNNReal
  let Dp : Measure ℝ := (Kp:ENNReal) • Measure.dirac 1
  let Dn : Measure ℝ := (Kn:ENNReal) • Measure.dirac (-1)
  let nu := M + Dp + Dn
  refine ⟨Kp,Kn,?_⟩
  change IsLevyMeasure nu ∧ nu.restrict S = Pi.restrict S ∧
    nu Bᶜ = 0 ∧ Integrable (fun x : ℝ => x) (nu.restrict A) ∧
    b + (∫ x in A,x ∂nu) = 0
  have hM0 : M {0} = 0 := by
    exact le_antisymm ((Measure.restrict_le_self (μ:=Pi) (s:=B) {0}).trans_eq hPi.1) bot_le
  have hNu0 : nu {0} = 0 := by
    simp [nu,Dp,Dn,hM0,Measure.add_apply,Measure.smul_apply]
  have hML : (∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂M) < ⊤ :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hPi.2
  have hNuL : (∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂nu) < ⊤ := by
    simp only [nu,Dp,Dn,lintegral_add_measure,lintegral_smul_measure]
    rw [lintegral_dirac,lintegral_dirac]
    simp only [show (1:ℝ)^2 = 1 by norm_num, show (-1:ℝ)^2 = 1 by norm_num, min_self, ENNReal.ofReal_one, smul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hML,ENNReal.coe_lt_top⟩,ENNReal.coe_lt_top⟩
  have hTr : IsLevyMeasure nu := ⟨hNu0,hNuL⟩
  have hDpS : Dp.restrict S = 0 := by
    simp [Dp,S,Measure.restrict_smul,restrict_dirac]
  have hDnS : Dn.restrict S = 0 := by
    simp [Dn,S,Measure.restrict_smul,restrict_dirac]
  have hSmall : nu.restrict S = Pi.restrict S := by
    simp only [nu,Measure.restrict_add,hDpS,hDnS,add_zero,M,Measure.restrict_restrict hS,
      inter_eq_left.mpr hSB]
  have hSupp : nu Bᶜ = 0 := by
    simp [nu,M,Dp,Dn,B,Measure.add_apply,Measure.restrict_apply,Measure.smul_apply]
  have hDpA : Dp.restrict A = Dp := by
    simp [Dp,A,Measure.restrict_smul,restrict_dirac]
  have hDnA : Dn.restrict A = Dn := by
    simp [Dn,A,Measure.restrict_smul,restrict_dirac]
  have hDpi : Integrable (fun x : ℝ => x) Dp := by
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hDni : Integrable (fun x : ℝ => x) Dn := by
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hR : nu.restrict A = M.restrict A + Dp + Dn := by
    simp only [nu,Measure.restrict_add,hDpA,hDnA]
  refine ⟨hTr,hSmall,hSupp,?_,?_⟩
  · rw [hR]
    exact (hMi.add_measure hDpi).add_measure hDni
  · rw [hR,integral_add_measure (hMi.add_measure hDpi) hDni,integral_add_measure hMi hDpi]
    have hp : (∫ x : ℝ, x ∂Dp) = (Kp:ℝ) := by simp [Dp,NNReal.smul_def]
    have hn : (∫ x : ℝ, x ∂Dn) = -(Kn:ℝ) := by simp [Dn,NNReal.smul_def]
    rw [hp,hn]
    have hcent : (Kp:ℝ) - (Kn:ℝ) = -m := by
      by_cases hm : 0 ≤ m
      · simp [Kp,Kn,Real.toNNReal_of_nonpos (neg_nonpos.mpr hm),Real.coe_toNNReal _ hm]
      · have hm' : 0 ≤ -m := by linarith
        simp [Kp,Kn,Real.toNNReal_of_nonpos (le_of_not_ge hm),Real.coe_toNNReal _ hm']
    dsimp [m] at hcent
    linarith
