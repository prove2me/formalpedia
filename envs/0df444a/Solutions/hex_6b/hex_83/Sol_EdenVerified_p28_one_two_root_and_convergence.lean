-- Prove2me | solution 1 for EdenVerified.p28_one_two_root_and_convergence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:22:32.810797+00:00
-- url     : https://prove2.me/submissions/11819c93-8bd4-44f0-9e8c-0f7aae881126

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_f7.hex_75.Thm_Eden_descending_radiusPairSpectrum_one_two
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_82.hex_79.Thm_Eden_evolution_origin
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_94.hex_31.Thm_Eden_frequencyEvolution_zero_time
import Theorems.hex_7c.hex_b1.Thm_Eden_kaplanYorkeDimension_one_two
import Theorems.hex_6c.hex_67.Thm_Eden_lyapunovExponent_antitone
import Theorems.hex_67.hex_53.Thm_Eden_lyapunovExponent_eq_of_limiting_radii
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_23.hex_b0.Thm_Eden_planarDiagonal_apply
import Theorems.hex_22.hex_a1.Thm_Eden_planarMovingPerturbation_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_7b.hex_18.Thm_Eden_radialDefect_at_one
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_65.hex_e8.Thm_Eden_radiusEvolution_at_one
import Theorems.hex_c5.hex_b7.Thm_Eden_radiusEvolution_at_sqrt_two
import Theorems.hex_d2.hex_50.Thm_Eden_radiusEvolution_at_zero
import Theorems.hex_b1.hex_fc.Thm_Eden_radiusEvolution_zero_time
import Theorems.hex_48.hex_b0.Thm_Eden_singularValueFunction_zero
import Theorems.hex_cd.hex_99.Thm_Eden_spectralProduct_zero
import Theorems.hex_33.hex_24.Thm_Eden_spectrumInterpolation_neg_iff
import Theorems.hex_f3.hex_5a.Thm_Eden_spectrumInterpolation_pos_one_two
import Theorems.hex_57.hex_a9.Thm_Eden_spectrumInterpolation_zero
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
import Theorems.hex_61.hex_73.Thm_Eden_tendsto_finiteTimeDimension
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_origin
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.frequencyEvolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarDiagonal_apply
attribute [local simp] Eden.planarMovingPerturbation_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDefect_at_one
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.radiusEvolution_at_one
attribute [local simp] Eden.radiusEvolution_at_sqrt_two
attribute [local simp] Eden.radiusEvolution_at_zero
attribute [local simp] Eden.radiusEvolution_zero_time
attribute [local simp] Eden.singularValueFunction_zero
attribute [local simp] Eden.spectralProduct_zero
attribute [local simp] Eden.spectrumInterpolation_zero
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified
namespace EdenVerified
theorem _root_.solution (c : ℝ) (hc : 4 < c)
    (p : PhaseSpace) (hp : p ∈ attractor)
    (hpair : (limitingSquaredRadius (radiusSq₁ p) = 1 ∧ limitingSquaredRadius (radiusSq₂ p) = 2) ∨
      (limitingSquaredRadius (radiusSq₁ p) = 2 ∧ limitingSquaredRadius (radiusSq₂ p) = 1)) :
    (∀ d : ℝ, d ∈ Ioo 0 (7/2) → 0 < spectrumInterpolation (lyapunovExponent c p) d) ∧
    spectrumInterpolation (lyapunovExponent c p) (7/2) = 0 ∧
    (∀ d : ℝ, d ∈ Ioc (7/2) 5 → spectrumInterpolation (lyapunovExponent c p) d < 0) ∧
    Tendsto (fun t : ℝ => finiteTimeDimension c t p) atTop (𝓝 (7/2)) := by
  have hs := (lyapunovExponent_eq_of_limiting_radii c p hpair).trans
    (descending_radiusPairSpectrum_one_two hc)
  have hdim : asymptoticDimension c p = 7/2 := by
    rw [asymptoticDimension, hs, kaplanYorkeDimension_one_two hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [hs]
    exact spectrumInterpolation_pos_one_two hd
  · rw [hs]
    norm_num [spectrumInterpolation, singularWeight, Fin.sum_univ_succ]
  · intro d hd
    apply (spectrumInterpolation_neg_iff (lyapunovExponent_antitone c p)
      (show d ∈ Icc 0 5 from ⟨by linarith [hd.1], hd.2⟩)).mpr
    change asymptoticDimension c p < d
    rw [hdim]
    exact hd.1
  · simpa only [hdim] using tendsto_finiteTimeDimension hc hp
end EdenVerified
