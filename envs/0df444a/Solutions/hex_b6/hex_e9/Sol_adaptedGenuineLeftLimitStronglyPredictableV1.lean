-- Prove2me | solution 1 for adaptedGenuineLeftLimitStronglyPredictableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:57:06.926283+00:00
-- url     : https://prove2.me/submissions/f2a512eb-141e-4d25-9142-cf52fce4f63f

import Theorems.hex_03.hex_00.Thm_genuineLeftLimitVersionIsLeftContinuousAtPositiveTimeV1
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X L : NNReal → Ω → ℝ) (hX : StronglyAdapted F X)
    (hzero : StronglyMeasurable[F 0] (L 0))
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w))) :
    IsStronglyPredictable F L := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · intro t
    by_cases ht : 0 < t
    · have hm : Tendsto Real.toNNReal (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa using (continuous_real_toNNReal.tendsto (t : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          by_cases hu0 : 0 ≤ u
          · exact (Real.toNNReal_lt_iff_lt_coe hu0).2 hu
          · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu0)]
            exact ht
      letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
      letI : (𝓝[<] t).NeBot := hm.neBot
      obtain ⟨S,hS⟩ := Filter.exists_seq_tendsto (𝓝[<] t)
      have hs' : ∀ᶠ n in atTop, S n < t := hS.eventually self_mem_nhdsWithin
      let f (n : ℕ) := X (min (S n) t)
      have hf (n : ℕ) : @Measurable Ω ℝ (F t) inferInstance (f n) :=
        (hX (min (S n) t)).measurable.mono (F.mono (min_le_right _ _)) le_rfl
      have he : Tendsto f atTop (𝓝 (L t)) := by
        apply tendsto_pi_nhds.mpr
        intro w
        refine ((hL w t ht).comp hS).congr' ?_
        filter_upwards [hs'] with n hn
        simp only [Function.comp_apply, f, min_eq_left hn.le]
      exact (@measurable_of_tendsto_metrizable Ω ℝ (F t) _ _ _ _ f (L t) hf he).stronglyMeasurable
    · have htz : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      exact hzero
  · intro w t
    by_cases ht : 0 < t
    · exact genuineLeftLimitVersionIsLeftContinuousAtPositiveTimeV1
        (fun s => X s w) (fun s => L s w) (hL w) t ht
    · have htz : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      simp [ContinuousWithinAt]

