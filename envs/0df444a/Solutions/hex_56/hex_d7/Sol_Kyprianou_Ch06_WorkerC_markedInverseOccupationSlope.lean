-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedInverseOccupationSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:55:12.59739+00:00
-- url     : https://prove2.me/submissions/e2640e11-36f3-4e33-87f8-ad0793193ff5

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal) (a : NNReal)
    (hMark : IsIndependentlyMarkedMaximumClock P X L)
    (hOccupation : ∀ᵐ w ∂P, ∀ t : NNReal,
      (∫ s in Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w then (1 : Real) else 0
          ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) =
            (a : Real) * (L t w : Real)) :
    ∀ᵐ w ∂P, Tendsto (fun t : NNReal =>
      (inverseLocalTime L t w).untopD 0 / t)
      (nhdsWithin 0 (Ioi 0)) (nhds a) := by
  classical
  obtain ⟨k,hk,M,hM,hSurv,_,_,hSum⟩ := hMark
  have hprob : P {w | 0 < M 0 w} = 1 := by simpa using hSurv 0 0
  have hpos : ∀ᵐ w ∂P, 0 < M 0 w := by
    rw [ae_iff]
    change P ({w | 0 < M 0 w}ᶜ) = 0
    rw [measure_compl (measurableSet_lt measurable_const (hM 0)) (by simp),hprob,measure_univ]
    simp
  have hInit : ∀ᵐ w ∂P, 0 < L 0 w := by
    filter_upwards [hpos,hSum] with w hw hs
    obtain ⟨h,he⟩ := hs 0
    have hempty : {u : NNReal | 0 < u ∧ u ≤ 0 ∧
        X u w = runningMaximum X u w} = ∅ := by
      ext u
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun h => (not_le_of_gt h.1) h.2.1
    have hc : h.toFinset.card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext u
      rw [Set.Finite.mem_toFinset, hempty]
      simp
    rw [he,hc]
    simpa using hw
  let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  have hnull : μ (Icc (0 : NNReal) 0) = 0 := by
    dsimp [μ]
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Icc,
      Measure.restrict_apply (measurableSet_Icc.preimage measurable_real_toNNReal)]
    have hset : Real.toNNReal ⁻¹' Icc (0 : NNReal) 0 ∩ Ici (0 : Real) =
        ({0} : Set Real) := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Icc,mem_Ici,mem_singleton_iff]
      constructor
      · rintro ⟨⟨_,hx⟩,hx0⟩
        exact le_antisymm (Real.toNNReal_le_iff_le_coe.mp hx) hx0
      · rintro rfl
        simp
    rw [hset]
    simp
  have ha : a = 0 := by
    obtain ⟨w,hw⟩ := (hInit.and hOccupation).exists
    have h := hw.2 0
    change (∫ s in Icc (0 : NNReal) 0,
      if X s w = runningMaximum X s w then (1 : Real) else 0 ∂μ) =
      (a : Real) * (L 0 w : Real) at h
    rw [Measure.restrict_eq_zero.mpr hnull] at h
    simp only [integral_zero_measure,eq_comm, mul_eq_zero] at h
    rcases h with h | h
    · exact_mod_cast h
    · exact (ne_of_gt (NNReal.coe_pos.mpr hw.1) h).elim
  rw [ha]
  filter_upwards [hInit] with w hw
  apply tendsto_const_nhds.congr'
  filter_upwards [(nhdsWithin_le_nhds (gt_mem_nhds hw) : ∀ᶠ t in nhdsWithin 0 (Ioi (0 : NNReal)), t < L 0 w)] with t ht
  have hz : inverseLocalTime L t w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0,ht,rfl⟩
  simp [hz]
