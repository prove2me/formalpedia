-- Prove2me | solution 1 for Eden.forwardOrbit_eq_secondCircle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:15:50.405881+00:00
-- url     : https://prove2.me/submissions/53cea427-a2b8-4669-bd39-bd3453167346

import Definitions.hex_f4.hex_bf.Def_Eden_PeriodicSets
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Definitions.hex_88.hex_f2.Def_Eden_CircleOrbits
import Theorems.hex_49.hex_8d.Thm_Eden_exists_planar_time_on_stationary_radius
import Theorems.hex_0a.hex_0f.Thm_Eden_secondCircle_invariant
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_82.hex_79.Thm_Eden_evolution_origin
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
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
import Theorems.hex_32.hex_d2.Thm_P2M_Eden_radiusSq__eq_zero_iff_1d70f4110486
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_origin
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
open Set
open Eden
namespace Eden
theorem _root_.solution (c : ℝ) {s : ℝ} (hs : s = 1 ∨ s = 2)
    {p : PhaseSpace} (hp : p ∈ secondCircle s) : forwardOrbit c p = secondCircle s := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact secondCircle_invariant c hs ht hp
  · intro hq
    obtain ⟨t, ht, hx, hy⟩ := exists_planar_time_on_stationary_radius
      (show (0 : ℝ) < Real.sqrt 2 by positivity) hs hp.2.1 hq.2.1
    refine ⟨t, ht.le, ?_⟩
    obtain ⟨hp₀, hp₁⟩ := (radiusSq₁_eq_zero_iff p).mp hp.1
    obtain ⟨hq₀, hq₁⟩ := (radiusSq₁_eq_zero_iff q).mp hq.1
    ext i
    fin_cases i <;> simp [evolution, hx, hy, hp₀, hp₁, hq₀, hq₁, hp.2.2, hq.2.2]
end Eden
