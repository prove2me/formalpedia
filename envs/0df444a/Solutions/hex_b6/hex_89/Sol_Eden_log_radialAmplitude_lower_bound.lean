-- Prove2me | solution 1 for Eden.log_radialAmplitude_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:32:03.927382+00:00
-- url     : https://prove2.me/submissions/308926db-baec-4a58-b537-15b245a3151d

import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_a7.hex_c9.Def_Eden_GrowthRates
import Definitions.hex_48.hex_d5.Def_Eden_SingularValues
import Definitions.hex_38.hex_fd.Def_Eden_FactorBounds
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ee.hex_bd.Thm_Eden_continuousOn_squaredRadiusEvolution_time
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_5a.hex_3f.Thm_Eden_log_radialAmplitude_eq_integral
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_38.hex_d9.Thm_Eden_radialRate_lower_bound
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_7b.hex_8e.Thm_Eden_squaredRadiusEvolution_le_two_iff
import Theorems.hex_ec.hex_2f.Thm_Eden_squaredRadiusEvolution_nonneg
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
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
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time


section
noncomputable section
open Set
namespace Eden
private theorem rate_intervalIntegrable {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    IntervalIntegrable (fun τ => f (squaredRadiusEvolution τ s))
      MeasureTheory.volume 0 t :=
  (hf.comp_continuousOn ((continuousOn_squaredRadiusEvolution_time s).mono
    (show Icc 0 t ⊆ Ici 0 from fun _ h => h.1))).intervalIntegrable_of_Icc ht
end Eden
end
end

set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {t s : ℝ} (ht : 0 ≤ t)
    (hs₀ : 0 ≤ s) (hs₂ : s ≤ 2) : -4 * t ≤ Real.log (radialAmplitude t s) := by
  rw [log_radialAmplitude_eq_integral ht hs₀]
  have ha : Continuous radialRate := by unfold radialRate; fun_prop
  have hi := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const (c := (-4 : ℝ))) (rate_intervalIntegrable ha ht s)
    (fun τ hτ => radialRate_lower_bound
      (squaredRadiusEvolution_nonneg hτ.1 hs₀)
      ((squaredRadiusEvolution_le_two_iff hτ.1).2 hs₂))
  simpa [mul_comm] using hi
end Eden
