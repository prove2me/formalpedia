-- Prove2me | solution 1 for Kyprianou.Ch07.finiteKernelMarginalCharacteristicTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:53:40.852835+00:00
-- url     : https://prove2.me/submissions/d56fcd3b-e913-4cb1-bb9c-9df144e0e2e4

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

/-- A finite nonnegative kernel integrated over a sigma-finite measure gives
    a finite marginal density, whose characteristic transform is the iterated
    integral of the weighted exponential. -/
theorem solution (M : Measure ℝ) [SFinite M]
    (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K)
    (hFin : (∫⁻ z, ∫⁻ x, K (z,x) ∂volume ∂M) < ⊤) :
    let G (x : ℝ) := ∫⁻ z, K (z,x) ∂M
    let Q := volume.withDensity G
    Q univ < ⊤ ∧
    ∀ θ : ℝ, charFun Q θ =
      ∫ z, ∫ x, (K (z,x)).toReal • Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I) ∂volume ∂M := by
  classical
  dsimp only
  let G (x : ℝ) := ∫⁻ z, K (z,x) ∂M
  have hG : Measurable G := Measurable.lintegral_prod_left (f := fun z x => K (z,x)) hK
  have hSwap : (∫⁻ x, G x ∂volume) = ∫⁻ z, ∫⁻ x, K (z,x) ∂volume ∂M :=
    (lintegral_lintegral_swap (f := fun z x => K (z,x)) hK.aemeasurable).symm
  have hGFin : (∫⁻ x, G x ∂volume) < ⊤ := hSwap ▸ hFin
  have hProd : (∫⁻ p, K p ∂(M.prod volume)) < ⊤ := by
    rw [lintegral_prod K hK.aemeasurable]
    exact hFin
  have hGae : ∀ᵐ x ∂(volume : Measure ℝ), G x < ⊤ :=
    ae_lt_top hG hGFin.ne
  refine ⟨by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]; exact hGFin,?_⟩
  intro θ
  let E (x : ℝ) := Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)
  have hE (x : ℝ) : ‖E x‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  let H (p : ℝ × ℝ) := (K p).toReal • E p.2
  have hH : Integrable H (M.prod volume) := by
    refine ⟨(show Measurable H from hK.ennreal_toReal.smul (by fun_prop)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    apply lt_of_le_of_lt _ hProd
    apply lintegral_mono
    intro p
    simp only [H,norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,hE,mul_one]
    exact ENNReal.ofReal_toReal_le
  rw [charFun_apply_real]
  change (∫ x, E x ∂volume.withDensity G) = _
  rw [integral_withDensity_eq_integral_toReal_smul hG hGae]
  rw [integral_integral_swap (f := fun z x => H (z,x)) hH]
  apply integral_congr_ae
  filter_upwards [hGae] with x hx
  have hKi : ∫⁻ z, K (z,x) ∂M ≠ ⊤ := hx.ne
  have hKm : Measurable (fun z => K (z,x)) := hK.comp (measurable_id.prodMk measurable_const)
  have hKae : ∀ᵐ z ∂M, K (z,x) < ⊤ :=
    ae_lt_top hKm hKi
  have hEq : (∫ z, (K (z,x)).toReal ∂M) = (G x).toReal := by
    rw [integral_toReal hKm.aemeasurable hKae]
  change (G x).toReal • E x = ∫ z, (K (z,x)).toReal • E x ∂M
  rw [integral_smul_const,hEq]
