-- Prove2me | solution 1 for Eden.attractor_subset_of_uniformlyAttractsBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:39:01.788145+00:00
-- url     : https://prove2.me/submissions/51dd227e-ce65-4012-95f8-6f8d66a0d2f7

import Definitions.hex_15.hex_f2.Def_Eden_PhysicalRadius
import Definitions.hex_d1.hex_f2.Def_Eden_AttractorDistance
import Definitions.hex_6e.hex_23.Def_Eden_StrictInvariance
import Definitions.hex_ef.hex_60.Def_Eden_UniformAttraction
import Theorems.hex_c2.hex_7f.Thm_Eden_uniformlyAttractsBounded_nonempty
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_3c.hex_d2.Thm_Eden_evolution_surjOn_attractor
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_2c.hex_3b.Thm_Eden_isCompact_attractor
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_65.hex_e8.Thm_Eden_radiusEvolution_at_one
import Theorems.hex_c5.hex_b7.Thm_Eden_radiusEvolution_at_sqrt_two
import Theorems.hex_d2.hex_50.Thm_Eden_radiusEvolution_at_zero
import Theorems.hex_b1.hex_fc.Thm_Eden_radiusEvolution_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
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
attribute [local simp] Eden.radiusEvolution_at_one
attribute [local simp] Eden.radiusEvolution_at_sqrt_two
attribute [local simp] Eden.radiusEvolution_at_zero
attribute [local simp] Eden.radiusEvolution_zero_time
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
theorem _root_.solution {c : ℝ} {C : Set PhaseSpace}
    (hclosed : IsClosed C) (hC : UniformlyAttractsBounded c C) : attractor ⊆ C := by
  intro p hp
  apply (hclosed.mem_iff_infDist_zero (uniformlyAttractsBounded_nonempty hC)).2
  apply le_antisymm _ Metric.infDist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨T, hT₀, hT⟩ := hC attractor isCompact_attractor.isBounded ε hε
  obtain ⟨q, hq, hqp⟩ := evolution_surjOn_attractor c hT₀ hp
  obtain ⟨r, hr, hpr⟩ := hT T le_rfl q hq
  rw [hqp] at hpr
  simpa only [zero_add] using (Metric.infDist_le_dist_of_mem hr).trans_lt hpr
end Eden
