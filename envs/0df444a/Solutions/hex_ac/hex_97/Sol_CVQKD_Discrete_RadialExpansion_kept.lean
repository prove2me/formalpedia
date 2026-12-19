-- Prove2me | solution 1 for CVQKD.Discrete.RadialExpansion.kept
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:32.546369+00:00
-- url     : https://prove2.me/submissions/20b6caaf-e0e9-486d-af14-a7b1849cc653

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_98.hex_55.Thm_CVQKD_Discrete_RadialExpansion_amplitude
import Theorems.hex_10.hex_5e.Thm_CVQKD_Operator_normalizingMass_pos

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}
open CVQKD.Discrete.RadialExpansion

theorem solution (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    {G : Set ParameterMatrix} (hg : MeasurableSet G) :
    MemLp (keptAmplitude n η g G) 2 (normalizedMeasure n η) ∧
    (∫ Λ, ‖keptAmplitude n η g G Λ‖^2 ∂normalizedMeasure n η) = keptCost n η g G ∧
    keptCost n η g G ≤ radialBudget n K q η := by
  have ht := normalizingMass_pos n hn h0 h1
  have hn0 : ENNReal.ofReal (normalizingMass n η) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  have hi : Integrable (keptAmplitude n η g G) (normalizedMeasure n η) := by
    rw [normalizedMeasure,integrable_smul_measure
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hn0)]
    exact ((h.amplitude h1).indicator hg).const_mul _
  have hx (Λ : ParameterMatrix) : ‖keptAmplitude n η g G Λ‖^2 =
      normalizingMass n η ^ 2 * G.indicator (radialEnergy g) Λ := by
    by_cases hΛ : Λ ∈ G
    · rw [keptAmplitude,rescaled,Set.indicator_of_mem hΛ,Set.indicator_of_mem hΛ,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,radialAmplitude_sq]
    · simp [keptAmplitude,rescaled,hΛ]
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  simp_rw [hx,normalizedMeasure]
  refine ⟨?_,?_,?_⟩
  · rw [integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hn0)]
    exact (h.energy.indicator hg).const_mul _
  · rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal ht.le,
      smul_eq_mul,integral_const_mul,← mul_assoc,integral_indicator hg,keptCost,
      show (normalizingMass n η)⁻¹ * normalizingMass n η ^ 2 = normalizingMass n η by field_simp]
  · exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral h.energy
      (Eventually.of_forall (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans h.cost) ht.le
