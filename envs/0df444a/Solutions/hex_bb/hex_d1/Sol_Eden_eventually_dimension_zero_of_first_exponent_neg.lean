-- Prove2me | solution 1 for Eden.eventually_dimension_zero_of_first_exponent_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:18:27.194881+00:00
-- url     : https://prove2.me/submissions/67483413-671b-4928-a48b-862802a990cc

import Definitions.hex_42.hex_5b.Def_Eden_DimensionConvergence
import Definitions.hex_50.hex_28.Def_Eden_EventualDimensionFormulas
import Theorems.hex_ae.hex_b9.Thm_Eden_kaplanYorkeIndex_eq_of_adjacent_signs
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_7b.hex_8d.Thm_Eden_finiteTimeDimension_eq_kaplanYorke
import Theorems.hex_ec.hex_10.Thm_Eden_kaplanYorkeDimension_of_index_zero
import Theorems.hex_19.hex_39.Thm_Eden_normalizedLogSingularValues_antitone
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_7b.hex_18.Thm_Eden_radialDefect_at_one
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_48.hex_b0.Thm_Eden_singularValueFunction_zero
import Theorems.hex_cd.hex_99.Thm_Eden_spectralProduct_zero
import Theorems.hex_57.hex_a9.Thm_Eden_spectrumInterpolation_zero
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
import Theorems.hex_e0.hex_08.Thm_Eden_tendsto_lyapunovExponent
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDefect_at_one
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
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
namespace Eden
theorem _root_.solution (c : ℝ) (p : PhaseSpace)
    (hlim : lyapunovExponent c p 0 < 0) :
    ∀ᶠ t in atTop, (∀ i, normalizedLogSingularValues c t p i < 0) ∧
      finiteTimeDimension c t p = 0 := by
  have he := (tendsto_lyapunovExponent c p 0).eventually (Iio_mem_nhds hlim)
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with t ht₀ ht
  have ha := normalizedLogSingularValues_antitone c ht p
  have hneg : ∀ i, normalizedLogSingularValues c t p i < 0 :=
    fun i => (ha (show (0 : Fin 5) ≤ i from Fin.zero_le i)).trans_lt ht₀
  refine ⟨hneg, ?_⟩
  rw [finiteTimeDimension_eq_kaplanYorke c ht p]
  apply kaplanYorkeDimension_of_index_zero
  apply kaplanYorkeIndex_eq_of_adjacent_signs ha (by omega) (by simp)
  simpa [spectrumPartialSum, spectrumEntry] using hneg 0
end Eden
