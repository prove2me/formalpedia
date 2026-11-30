-- Prove2me | solution 1 for Eden.isGreatest_exteriorRate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:43:09.176993+00:00
-- url     : https://prove2.me/submissions/57e85f87-ad03-4dd1-85cf-479a2208a03a

import Definitions.hex_59.hex_1e.Def_Eden_ExteriorLimits
import Definitions.hex_63.hex_92.Def_Eden_SelectedSums
import Definitions.hex_32.hex_3a.Def_Eden_KaplanYorke
import Mathlib.Topology.Order.LiminfLimsup
import Definitions.hex_e4.hex_f3.Def_Eden_ExteriorMaximalGrowth
import Theorems.hex_36.hex_a4.Thm_Eden_exteriorRate_eq_sum
import Theorems.hex_42.hex_a4.Thm_Eden_spectrumPartialSum_eq_fin_sum
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_71.hex_e3.Thm_Eden_isGreatest_selected_sum
import Theorems.hex_6c.hex_67.Thm_Eden_lyapunovExponent_antitone
import Theorems.hex_16.hex_61.Thm_Eden_multiset_lyapunovExponent
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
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



set_option autoImplicit true
noncomputable section
open Filter Set
open scoped Topology
open Eden
namespace Eden
theorem _root_.solution {k : ℕ} (hk : k ≤ 5) (c : ℝ) (p : PhaseSpace) :
    IsGreatest (Set.range (exteriorRate k c p)) (spectrumPartialSum (lyapunovExponent c p) k) := by
  have h := isGreatest_selected_sum hk (lyapunovExponent_antitone c p) (multiset_lyapunovExponent c p)
  rw [spectrumPartialSum_eq_fin_sum hk]
  convert h using 1
  ext r
  simp only [Set.mem_range, Set.mem_ofPred_eq, exteriorRate_eq_sum]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, hs.symm⟩
end Eden
