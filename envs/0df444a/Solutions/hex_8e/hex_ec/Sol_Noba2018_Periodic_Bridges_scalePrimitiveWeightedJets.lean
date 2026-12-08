-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scalePrimitiveWeightedJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:29.912278+00:00
-- url     : https://prove2.me/submissions/f4a7d2bd-2fad-49d0-9815-413ea436c312

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5f.hex_43.Thm_AvramDividend_Classical_bv_scale_weighted_deriv_transform_of_boundary
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A)
    (hA1 : ∀ t > 0, HasDerivAt A (deriv A t) t)
    (hU1 : ∀ t > 0, deriv (Wbar A) t = A t)
    (θ : ℝ) (ht : 0 < θ) (hψ : d < L.ψ θ) :
    let U := Wbar A
    let E (x : ℝ) := Real.exp (-(θ*x))
    let Z := ∫ x in Ioi (0 : ℝ), E x*U x
    IntegrableOn (fun x => E x*U x) (Ioi 0) ∧
    IntegrableOn (fun x => E x*deriv U x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z ∧
    IntegrableOn (fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*(L.σ^2/2*iteratedDeriv 2 U x)) = (L.σ^2/2)*θ^2*Z := by
  let U := Wbar A
  let E (x : ℝ) := Real.exp (-(θ*x))
  let Z := ∫ x in Ioi (0 : ℝ), E x*U x
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  obtain ⟨hI,hE⟩ := hA.2.2.2.2 θ ht.le hψ
  obtain ⟨hUI,hUE⟩ := positive_laplace_interval_primitive_real A θ ht hI
  have hZ : Z = (L.ψ θ-d)⁻¹/θ := by
    change (∫ x in Ioi (0 : ℝ), E x*(∫ s in (0 : ℝ)..x, A s)) = _
    rw [hUE,hE]
  have hpos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have he1 : (fun x => E x*A x) =ᵐ[μ] fun x => E x*deriv U x :=
    hpos.mono fun x hx => by
      change E x * A x = E x * deriv (Wbar A) x
      rw [hU1 x hx]
  have h1I : IntegrableOn (fun x => E x*deriv U x) (Ioi 0) := hI.congr he1
  have h1E : (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z := by
    change (∫ x, E x*deriv U x ∂μ) = _
    rw [← integral_congr_ae he1,hE,hZ]
    field_simp [ht.ne'] <;> ring
  refine ⟨hUI,h1I,h1E,?_⟩
  by_cases hσ : L.σ = 0
  · simp [hσ]
  · have hs : 0 < L.σ := lt_of_le_of_ne L.σ_nonneg (Ne.symm (show L.σ ≠ 0 from hσ))
    have hA0 := scaleFunction_zero_origin_gaussian_without_standing L d hd A hA hs
    have hb := bv_scale_weighted_deriv_transform_of_boundary L d A hA θ ht.le hψ
      (hA.2.2.1 0 (mem_Ici.mpr le_rfl)) (fun x hx => hA1 x hx) hI hE
    rw [hA0,sub_zero] at hb
    have hp : 0 < θ*(L.ψ θ-d)⁻¹ := mul_pos ht (inv_pos.mpr (sub_pos.mpr hψ))
    have hDI : IntegrableOn (fun x => E x*deriv A x) (Ioi 0) := by
      by_contra hn
      change ¬ Integrable (fun x => E x*deriv A x) μ at hn
      rw [integral_undef hn] at hb
      exact hp.ne' hb.symm
    have hEq : (fun x => (L.σ^2/2)*(E x*deriv A x)) =ᵐ[μ]
        fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x) := by
      filter_upwards [hpos] with x hx
      have hh := avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv L d A hA x hx
      change iteratedDeriv 2 U x = deriv A x at hh
      rw [hh]
      ring
    refine ⟨(hDI.const_mul _).congr hEq,?_⟩
    change (∫ x, E x*(L.σ^2/2*iteratedDeriv 2 U x) ∂μ) = (L.σ^2/2)*θ^2*Z
    rw [← integral_congr_ae hEq,integral_const_mul,hb,hZ]
    field_simp [ht.ne'] <;> ring
