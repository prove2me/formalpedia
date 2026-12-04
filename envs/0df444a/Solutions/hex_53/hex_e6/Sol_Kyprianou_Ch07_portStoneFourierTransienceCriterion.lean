-- Prove2me | solution 1 for Kyprianou.Ch07.portStoneFourierTransienceCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:00:42.094237+00:00
-- url     : https://prove2.me/submissions/742369a1-5c03-43cd-9e6e-b7af1e801e53

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Theorems.hex_b4.hex_5b.Thm_Kyprianou_Ch07_levyExpectedOccupationDeterminesClassV2
import Theorems.hex_c0.hex_58.Thm_Kyprianou_Ch07_exponentialSkeletonOccupationAndCharacteristicV2
import Theorems.hex_ec.hex_20.Thm_Kyprianou_Ch07_iidRealWalkFourierOccupationCriterionV2
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Kyprianou.Ch07

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hExponent : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (theta : Complex) * (X t omega : Complex)) ∂P) =
      Complex.exp (-((t : Real) : Complex) * Psi theta)) :
    let finiteFourierOccupation : Prop :=
      ∃ epsilon : Real, 0 < epsilon ∧
        (∀ theta : Real, theta ∈ Set.Ioo (-epsilon) epsilon →
          theta ≠ 0 → Psi theta ≠ 0) ∧
        IntegrableOn (fun theta : Real => (1 / Psi theta).re)
          (Set.Ioo (-epsilon) epsilon) volume
    (IsTransientLevyProcess P X ↔ finiteFourierOccupation) ∧
    (IsRecurrentLevyProcess P X ↔ ¬ finiteFourierOccupation) := by
  have exponentialSkeletonFourierReciprocalV2
      (z : ℂ) (hz : z ≠ 0) (hpos : 0 ≤ z.re) :
      (1 - (1 + z)⁻¹)⁻¹ = 1 + z⁻¹ := by
    have hq : 1 + z ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
      linarith
    have hden : (1 - (1 + z)⁻¹) = z / (1 + z) := by
      (field_simp [hq]; ring)
    rw [hden, inv_div]
    (field_simp [hz]; ring)
  have positiveReOfExponent
      {Omega : Type} [MeasurableSpace Omega]
      (P : Measure Omega) [IsProbabilityMeasure P]
      (X : NNReal → Omega → Real) (Psi : Real → Complex)
      (hExponent : ∀ (t : NNReal) (theta : Real),
        (∫ omega, Complex.exp
          (Complex.I * (theta : Complex) * (X t omega : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) * Psi theta))
      (θ : ℝ) : 0 ≤ (Psi θ).re := by
    have h := congrArg norm (hExponent 1 θ)
    simp only [NNReal.coe_one, Complex.ofReal_one, neg_mul, one_mul, Complex.norm_exp,
      Complex.neg_re] at h
    have hLe : ‖∫ w, Complex.exp
        (Complex.I * (θ : ℂ) * (X 1 w : ℂ)) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp (h ▸ hLe))
  have integrableOnShiftedReciprocal
      (M : Measure ℝ) (z : ℝ → ℂ) (hM : ∀ θ, charFun M θ = (1 + z θ)⁻¹)
      (hpos : ∀ θ, 0 ≤ (z θ).re) (ε : ℝ)
      (hz : ∀ θ ∈ Ioo (-ε) ε, θ ≠ 0 → z θ ≠ 0) :
      IntegrableOn (fun θ : ℝ => ((1 - charFun M θ)⁻¹).re) (Ioo (-ε) ε) volume ↔
        IntegrableOn (fun θ : ℝ => (1 / z θ).re) (Ioo (-ε) ε) volume := by
    have ht : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := ae_iff.mpr (by simp)
    let μ : Measure ℝ := volume.restrict (Ioo (-ε) ε)
    have hEq : (fun θ : ℝ => ((1 - charFun M θ)⁻¹).re) =ᵐ[μ]
        (fun θ : ℝ => 1 + (1 / z θ).re) := by
      filter_upwards [ht.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Ioo] with θ hθ hm
      simpa [hM θ, one_div, Complex.add_re] using
        congrArg Complex.re (exponentialSkeletonFourierReciprocalV2 (z θ) (hz θ hm hθ) (hpos θ))
    have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    constructor
    · intro h
      have hSub := (h.congr hEq).sub hc
      have he : ((fun θ : ℝ => 1 + (1 / z θ).re) - (fun _ => 1)) =
          fun θ : ℝ => (1 / z θ).re := by
        funext θ
        simp only [Pi.sub_apply]
        ring
      exact he ▸ hSub
    · intro h
      exact (hc.add h).congr hEq.symm
  dsimp
  obtain ⟨M, instM, hM, hG⟩ := exponentialSkeletonOccupationAndCharacteristicV2 P X Psi hX hExponent
  letI := instM
  have hZ (θ : ℝ) : charFun M θ ≠ 1 ↔ Psi θ ≠ 0 := by
    rw [hM]
    constructor
    · intro h he
      simp [he] at h
    · intro h he
      apply h
      have hh := congrArg Inv.inv he
      simpa using hh
  have hpos := positiveReOfExponent P X Psi hExponent
  have h : (∃ a : ℝ, 0 < a ∧ (∫⁻ w, occupationTime X a w ∂P) < ⊤) ↔
    ∃ ε : ℝ, 0 < ε ∧ (∀ θ ∈ Ioo (-ε) ε, θ ≠ 0 → Psi θ ≠ 0) ∧
      IntegrableOn (fun θ : ℝ => (1 / Psi θ).re) (Ioo (-ε) ε) volume := by
    have hWalk := iidRealWalkFourierOccupationCriterionV2 M
    constructor
    · rintro ⟨a, ha, hfin⟩
      obtain ⟨ε, hε, hn, hi⟩ := hWalk.mp ⟨a, ha, (hG a ha) ▸ hfin⟩
      have hP (θ : ℝ) (ht : θ ∈ Ioo (-ε) ε) (hz : θ ≠ 0) := (hZ θ).mp (hn θ ht hz)
      exact ⟨ε, hε, hP, (integrableOnShiftedReciprocal M Psi hM hpos ε hP).mp hi⟩
    · rintro ⟨ε, hε, hP, hi⟩
      obtain ⟨a, ha, hfin⟩ := hWalk.mpr
        ⟨ε, hε, fun θ ht hz => (hZ θ).mpr (hP θ ht hz),
          (integrableOnShiftedReciprocal M Psi hM hpos ε hP).mpr hi⟩
      exact ⟨a, ha, (hG a ha).symm ▸ hfin⟩
  obtain ⟨hT,hR⟩ := levyExpectedOccupationDeterminesClassV2 P X hX
  exact ⟨hT.trans h, hR.trans (not_congr h)⟩

