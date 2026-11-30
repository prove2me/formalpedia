-- Prove2me | solution 1 for AvramDividend.Classical.chat07_vcstar_cap_harmonic_of_continuity_and_matched_jets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-21T11:48:08.54417+00:00
-- url     : https://prove2.me/submissions/0cf57173-c608-4f2e-b181-7b2c3715e926

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_ec.hex_c1.Thm_AvramDividend_Classical_chat07_scaledW_endpoint_harmonic_of_continuous_residual
import Theorems.hex_d9.hex_70.Thm_AvramDividend_Classical_generator_boundary_left_germ_congr
import Theorems.hex_8e.hex_85.Thm_AvramDividend_Classical_vcstar_eq_scaledW_le_cstar_of_support
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Defs.Filter

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-! Exact nonlocal cap transfer given the scale residual and matching jets. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ)
    (hsupport : ∀ z : ℝ, z < 0 → W z = 0)
    (a : ℝ) (ha : 0 < a) (hbarrier : a = (cstar W).toReal)
    (hdom : X.GeneratorIntegrable W a)
    (hcont : ContinuousOn
      (fun z : ℝ => X.generator W z - q * W z) (Ioc 0 a))
    (hinside : ∀ x ∈ Ioo 0 a,
      X.generator W x - q * W x = 0)
    (hder : deriv (vcstar W) a =
      deriv (fun z : ℝ => divE (W z) (scaleDeriv W a)) a)
    (hsecond : iteratedDeriv 2 (vcstar W) a =
      iteratedDeriv 2
        (fun z : ℝ => divE (W z) (scaleDeriv W a)) a) :
    X.GeneratorIntegrable (vcstar W) a ∧
      X.generator (vcstar W) a - q * vcstar W a = 0 := by
  subst a
  let u : ℝ → ℝ :=
    fun z => divE (W z) (scaleDeriv W (cstar W).toReal)
  obtain ⟨hdomU, hzeroU⟩ :=
    chat07_scaledW_endpoint_harmonic_of_continuous_residual
      X q W (cstar W).toReal ha hdom hcont hinside
  have hleft : ∀ z : ℝ, z ≤ (cstar W).toReal →
      vcstar W z = u z := by
    intro z hz
    exact vcstar_eq_scaledW_le_cstar_of_support W hsupport z hz
  obtain ⟨hiff, heq⟩ :=
    generator_boundary_left_germ_congr
      X (vcstar W) u (cstar W).toReal hleft hder hsecond
  refine ⟨hiff.mpr hdomU, ?_⟩
  have hval : vcstar W (cstar W).toReal = u (cstar W).toReal :=
    hleft (cstar W).toReal le_rfl
  rw [heq, hval]
  exact hzeroU
