-- Prove2me | solution 1 for canonicalLeftLimitOfPositiveTimeShiftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:59:21.651397+00:00
-- url     : https://prove2.me/submissions/267f1e25-6b6d-4750-895a-bc3ef716db64

import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    (X : NNReal → ℝ) (s u : NNReal) (hu : 0 < u)
    (h : Tendsto X (𝓝[<] (s+u)) (𝓝 (Function.leftLim X (s+u)))) :
    Function.leftLim (fun t => X (s+t) - X s) u =
      Function.leftLim X (s+u) - X s := by
  have hshift : Tendsto (fun t : NNReal => s+t) (𝓝[<] u) (𝓝[<] (s+u)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin (s := Iio u)] with r hr
           exact add_lt_add_right hr s⟩
  have hLim : Tendsto (fun t => X (s+t) - X s) (𝓝[<] u)
      (𝓝 (Function.leftLim X (s+u) - X s)) := (h.comp hshift).sub_const (X s)
  have hpos : Tendsto Real.toNNReal (𝓝[<] (u:ℝ)) (𝓝[<] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (u:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      by_cases hr0 : 0 ≤ r
      · exact (Real.toNNReal_lt_iff_lt_coe hr0).2 hr
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hr0)]
        exact hu
  letI hbot : (𝓝[<] (u:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  letI hubot : (𝓝[<] u).NeBot := hpos.neBot
  have hEx : ∃ y : ℝ, Tendsto (fun t => X (s+t) - X s) (𝓝[<] u) (𝓝 y) := ⟨_,hLim⟩
  have hl := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
    (f := fun t => X (s+t) - X s) (a := u) (by simpa using hEx)
  unfold Function.leftLimWithin at hl
  rw [show Iio u ∩ (univ : Set NNReal) = Iio u from inter_univ _] at hl
  have hl' : Tendsto (fun t => X (s+t) - X s) (𝓝[<] u)
      (𝓝 (Function.leftLim (fun t => X (s+t) - X s) u)) := hl
  exact tendsto_nhds_unique hl' hLim

