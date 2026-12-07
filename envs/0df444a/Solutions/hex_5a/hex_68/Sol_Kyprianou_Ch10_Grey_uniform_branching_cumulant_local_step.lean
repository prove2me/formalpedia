-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.uniform_branching_cumulant_local_step
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:49:38.067754+00:00
-- url     : https://prove2.me/submissions/b0214d5c-489c-4088-9049-a3d829c412b2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hm : ∀ t : Time, Monotone (u t))
    (hψ : Continuous (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (B : Time) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : Time, 0 < d ∧ ∀ (h a : Time), 0 < h → h < d → a ≤ B →
      |u h a - (a : ℝ)+(h : ℝ)*Mechanism.psi T a| ≤ ε*(h : ℝ) := by
  let ψ := fun z : ℝ => Mechanism.psi T z.toNNReal
  let K := Icc (0 : ℝ) ((B : ℝ)+1)
  have hK : IsCompact K := isCompact_Icc
  have hCont := (hu.2 0 le_rfl B).2.continuousWithinAt
  have hT : Tendsto (fun s => u s B) (nhdsWithin (0 : ℝ) (Ici 0)) (nhds (u 0 B)) := hCont.tendsto
  rw [hu.1 B] at hT
  have hNB : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ici 0), u t B < (B : ℝ)+1 :=
    hT.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨d₀,hd₀,H₀⟩ := Metric.mem_nhdsWithin_iff.mp hNB
  have hLocal (t : ℝ) (ht : 0 ≤ t) (hd : t < d₀) (a : Time) (ha : a ≤ B) : u t a ∈ K := by
    have htB : u t B < (B : ℝ)+1 := H₀ ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg ht] using hd,ht⟩
    have hU : u t a ≤ u t B := by
      simpa only [Real.coe_toNNReal _ ht] using hm t.toNNReal ha
    exact ⟨(hu.2 t ht a).1,hU.trans htB.le⟩
  obtain ⟨M,hM⟩ := hK.bddAbove_image ((continuous_norm.comp hψ).continuousOn)
  let C := max 1 M
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hψB {z : ℝ} (hz : z ∈ K) : ‖ψ z‖ ≤ C := (hM ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  obtain ⟨e,he,hE⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hψ.continuousOn) ε hε
  let dR := min d₀ (e/C)
  have hdR : 0 < dR := lt_min hd₀ (div_pos he hC)
  refine ⟨dR.toNNReal,Real.toNNReal_pos.mpr hdR,?_⟩
  intro h a hhp hhd ha
  have hh : (h : ℝ) < dR := by
    have H : (h : ℝ) < (dR.toNNReal : ℝ) := by exact_mod_cast hhd
    rwa [Real.coe_toNNReal _ hdR.le] at H
  have hh0 : (h : ℝ) < d₀ := hh.trans_le (min_le_left _ _)
  have hh1 : (h : ℝ) < e/C := hh.trans_le (min_le_right _ _)
  have hEq (t : ℝ) (ht : 0 ≤ t) :
      u t a - (a : ℝ) = ∫ r in (0 : ℝ)..t, -ψ (u r a) := by
    have HC : ContinuousOn (fun r => u r a) (Icc (0 : ℝ) t) :=
      fun r hr => ((hu.2 r hr.1 a).2.continuousWithinAt).mono Icc_subset_Ici_self
    have hI : IntervalIntegrable (fun r => -ψ (u r a)) volume 0 t :=
      ((hψ.neg.continuousOn.comp HC (mapsTo_univ _ _))).intervalIntegrable_of_Icc ht
    rw [← hu.1 a]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht HC
      (fun r hr => (hu.2 r hr.1.le a).2.hasDerivAt (Ici_mem_nhds hr.1)) hI).symm
  have hClose (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (h : ℝ)) : dist (u t a) (a : ℝ) < e := by
    rw [Real.dist_eq,hEq t ht.1,← Real.norm_eq_abs]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := C) (f := fun r => -ψ (u r a))
      (fun r hr => by
        rw [uIoc_of_le ht.1] at hr
        rw [norm_neg]
        exact hψB (hLocal r hr.1.le (hr.2.trans_lt (ht.2.trans_lt hh0)) a ha))
    simp only [sub_zero,abs_of_nonneg ht.1] at H
    exact H.trans_lt ((mul_le_mul_of_nonneg_left ht.2 hC.le).trans_lt (by
      rw [mul_comm]; exact (lt_div_iff₀ hC).mp hh1))
  have hB0 : (a : ℝ) ∈ K := ⟨a.coe_nonneg, (by exact_mod_cast ha : (a : ℝ) ≤ (B : ℝ)).trans (by linarith)⟩
  have HC : ContinuousOn (fun t => u t a) (uIcc (0 : ℝ) (h : ℝ)) := by
    rw [uIcc_of_le h.coe_nonneg]
    exact fun t ht => ((hu.2 t ht.1 a).2.continuousWithinAt).mono Icc_subset_Ici_self
  have hI : IntervalIntegrable (fun t => -ψ (u t a)) volume 0 (h : ℝ) :=
    (hψ.neg.continuousOn.comp HC (mapsTo_univ _ _)).intervalIntegrable
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (h : ℝ)) (C := ε) (f := fun t => ψ (a : ℝ) + (-ψ (u t a)))
    (fun t ht => by
      rw [uIoc_of_le h.coe_nonneg] at ht
      have htC := Ioc_subset_Icc_self ht
      have he' := hE _ (hLocal t ht.1.le (ht.2.trans_lt hh0) a ha) _ hB0 (hClose t htC)
      rw [Real.dist_eq,abs_sub_comm] at he'
      simpa [ψ,sub_eq_add_neg,Real.norm_eq_abs] using he'.le)
  rw [intervalIntegral.integral_add intervalIntegrable_const hI,
    intervalIntegral.integral_const,← hEq h h.coe_nonneg] at H
  simpa [ψ,Real.norm_eq_abs,abs_of_nonneg h.coe_nonneg,add_comm,mul_comm,smul_eq_mul] using H
