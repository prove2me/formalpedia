-- Prove2me | solution 1 for strictPrefixCoordinatesAtContinuousHorizonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:21:23.599103+00:00
-- url     : https://prove2.me/submissions/b38bddcb-6f5a-4711-92dd-d7f76b86eecb

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (X Xleft : NNReal → Ω → ℝ) (w : Ω)
    (t : NNReal) (ht : 0 < t)
    (hBd : BddAbove ((fun u => X u w) '' Icc 0 t))
    (hCont : ContinuousWithinAt (fun u => X u w) (Iio t) t)
    (hLeft : Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds (Xleft t w))) :
    sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w} = runningMaximum X t w ∧
    sSup {r : NNReal | r < t ∧ X r w = runningMaximum X r w} =
      lastEpochAtRunningMaximum X t w ∧ Xleft t w = X t w := by
  have htm : Tendsto Real.toNNReal (nhdsWithin (t:ℝ) (Iio (t:ℝ))) (nhdsWithin t (Iio t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Iio (t:ℝ))] with u hu
      by_cases h : 0 ≤ u
      · exact (Real.toNNReal_lt_iff_lt_coe h).2 hu
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge h)]
        exact ht
  letI : (nhdsWithin (t:ℝ) (Iio (t:ℝ))).NeBot := nhdsWithin_Iio_neBot le_rfl
  haveI : (nhdsWithin t (Iio t)).NeBot := htm.neBot
  let S : Set ℝ := {h | ∃ r : NNReal, r < t ∧ h = X r w}
  let T : Set ℝ := (fun u => X u w) '' Icc 0 t
  have hS : S.Nonempty := ⟨X 0 w, 0,ht,rfl⟩
  have sub : S ⊆ T := by rintro _ ⟨r,hr,rfl⟩; exact ⟨r,⟨zero_le,hr.le⟩,rfl⟩
  have hXt : X t w ≤ sSup S := by
    refine le_of_tendsto hCont ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
    exact le_csSup (hBd.mono sub) ⟨s,hs,rfl⟩
  constructor
  · change sSup S = sSup T
    apply le_antisymm (csSup_le_csSup hBd hS sub)
    apply csSup_le (hS.mono sub)
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.2.lt_or_eq with h | rfl
    · exact le_csSup (hBd.mono sub) ⟨u,h,rfl⟩
    · exact hXt
  · refine ⟨?_,tendsto_nhds_unique hLeft hCont⟩
    unfold lastEpochAtRunningMaximum
    have hz : 0 ∈ {r : NNReal | r < t ∧ X r w = runningMaximum X r w} := by
      refine ⟨ht,?_⟩
      simp [runningMaximum]
    rw [insert_eq_of_mem hz]
