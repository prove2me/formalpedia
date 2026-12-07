-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.forward_lamperti_initial_population
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:16:32.523775+00:00
-- url     : https://prove2.me/submissions/7bc4673f-2b4d-4b71-80d1-3ac70158c879

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (w : Ω) (hζ : 0 < ζ w) (h0 : 0 < X.path 0 w)
    (hm : Measurable (fun t => X.path t w))
    (hr : Tendsto (fun t => X.path t w) (nhdsWithin 0 (Ici 0)) (nhds (X.path 0 w))) :
    lampertiForward X ζ w 0 = ENNReal.ofReal (X.path 0 w) := by
  let f (z : ℝ) := Clock.positiveReciprocal (X.path (Real.toNNReal z) w)
  have ho : Measurable Clock.positiveReciprocal :=
    Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp measurable_inv) measurable_const
  have hf : Measurable f := ho.comp (hm.comp continuous_real_toNNReal.measurable)
  have hs : Function.support f = univ := by
    ext z
    by_cases hz : 0 < X.path (Real.toNNReal z) w
    · simp [Function.support,f,Clock.positiveReciprocal,hz,(inv_pos.mpr hz).not_ge]
    · simp [Function.support,f,Clock.positiveReciprocal,hz]
  have hpos (t : Time) (ht : 0 < t) : 0 < Clock.reciprocal X.path w t := by
    change 0 < ∫⁻ s in Icc (0 : ℝ) (t : ℝ), f s
    rw [setLIntegral_pos_iff hf,hs,univ_inter,Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr ht)
  have hi : Clock.inverse (Clock.reciprocal X.path w) ((0 : Time) : Mass) = 0 := by
    apply le_antisymm _ zero_le
    by_contra! h
    obtain ⟨r,hp,hr'⟩ := exists_between h
    have H : Clock.inverse (Clock.reciprocal X.path w) ((0 : Time) : Mass) ≤ r := by
      apply sInf_le
      exact ⟨hr'.ne_top,by simpa using hpos r.toNNReal (ENNReal.toNNReal_pos hp.ne' hr'.ne_top)⟩
    exact hr'.not_ge H
  have htau : 0 < Levy.firstStrictNegative X.path w := by
    have H := hr.eventually (lt_mem_nhds h0)
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp H
    let δ : Time := Real.toNNReal d
    have hδr : (δ : ℝ) = d := Real.coe_toNNReal _ hd.le
    have hδ : 0 < δ := Real.toNNReal_pos.mpr hd
    refine (ENNReal.coe_pos.mpr hδ).trans_le ?_
    apply le_sInf
    rintro r ⟨hrf,hrn⟩
    by_contra! hrd
    have hrd' : r.toNNReal < δ := by
      rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hrf]
      exact hrd
    have hb : r.toNNReal ∈ Metric.ball (0 : Time) d := by
      rwa [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,
        abs_of_nonneg r.toNNReal.coe_nonneg,← hδr,NNReal.coe_lt_coe]
    exact (hball ⟨hb,mem_Ici.mpr zero_le⟩).not_gt hrn
  unfold lampertiForward
  dsimp only
  rw [hi]
  simp [hζ.not_ge,htau.not_ge]
