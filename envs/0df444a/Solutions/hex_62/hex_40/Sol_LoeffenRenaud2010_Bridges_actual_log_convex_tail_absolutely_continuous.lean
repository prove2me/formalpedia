-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_log_convex_tail_absolutely_continuous
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:29:26.997653+00:00
-- url     : https://prove2.me/submissions/902ba63c-e31c-4bf7-8e3d-73aaa26bcf29
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Ring
import Theorems.hex_38.hex_01.Thm_LoeffenRenaud2010_Bridges_log_convex_compact_lipschitz
import Theorems.hex_b9.hex_79.Thm_LoeffenRenaud2010_Bridges_local_cdf_lipschitz_density
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hz : ν (Ici 0)=0)
    (hfin : ∀ t < 0, ν (Iio t) < ⊤)
    (hLog : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail ν)) :
    ν ≪ (volume : Measure ℝ) := by
  let f := LoeffenRenaud2010.jumpTail ν
  let G := fun t => (ν (Iio t)).toReal
  have he (t : ℝ) : G t = f (-t) := by simp [G,f,LoeffenRenaud2010.jumpTail]
  have hC : ContinuousOn f (Ioi 0) := by
    rcases hLog with hz|⟨hp,hl⟩
    · exact continuous_const.continuousOn.congr (fun t ht => hz t ht)
    · exact (Real.continuous_exp.comp_continuousOn (hl.continuousOn isOpen_Ioi)).congr (fun t ht => (Real.exp_log (hp t ht)).symm)
  have hL := LoeffenRenaud2010.Bridges.log_convex_compact_lipschitz f hLog hC
  have hsub (a b : ℝ) (hab : a < b) (hb : b < 0) : ν.restrict (Ico a b) ≪ (volume : Measure ℝ) := by
    have Hfin : ν (Ico a b) < ⊤ := (measure_mono Ico_subset_Iio_self).trans_lt (hfin b hb)
    have hM : MonotoneOn G (Icc a b) := by
      intro u hu v hv huv
      exact ENNReal.toReal_mono (hfin v (hv.2.trans_lt hb)).ne (measure_mono (Iio_subset_Iio huv))
    obtain ⟨L,hL0,hLc⟩ := hL (-b) (-a) (neg_pos.mpr hb) (neg_le_neg hab.le)
    have hLip : LipschitzOnWith L.toNNReal G (Icc a b) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      have hu' : -u ∈ Icc (-b) (-a) := ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩
      have hv' : -v ∈ Icc (-b) (-a) := ⟨neg_le_neg hv.2,neg_le_neg hv.1⟩
      have H := hLc (-u) hu' (-v) hv'
      rw [show -u-(-v)=-(u-v) by ring,abs_neg] at H
      simpa only [Real.dist_eq,he,Real.coe_toNNReal _ hL0] using H
    have hAC : AbsolutelyContinuousOnInterval G a b :=
      (show LipschitzOnWith L.toNNReal G (uIcc a b) by rwa [uIcc_of_le hab.le]).absolutelyContinuousOnInterval
    refine LoeffenRenaud2010.Bridges.local_cdf_lipschitz_density ν G a b hab Hfin hM hAC ?_
    intro u v hau hvb huv
    have hv0 := hvb.trans_lt hb
    have hu0 := huv.trans hv0
    have hf' : ν (Ico u v) < ⊤ := (measure_mono Ico_subset_Iio_self).trans_lt (hfin v hv0)
    have hset : Iio u ∪ Ico u v = Iio v := by
      ext t
      simp only [mem_union,mem_Iio,mem_Ico]
      constructor
      · rintro (h|h)
        · exact h.trans huv
        · exact h.2
      · intro h
        exact (lt_or_ge t u).imp_right (fun k => ⟨k,h⟩)
    have hdis : Disjoint (Iio u) (Ico u v) := by
      rw [Set.disjoint_left]
      exact fun _ h k => (not_lt_of_ge k.1) h
    have hsum : ν (Iio v) = ν (Iio u)+ν (Ico u v) := by
      rw [← hset,measure_union hdis measurableSet_Ico]
    have hG : G v-G u=(ν (Ico u v)).toReal := by
      unfold G
      rw [hsum,ENNReal.toReal_add (hfin u hu0).ne hf'.ne,add_sub_cancel_left]
    rw [hG,ENNReal.ofReal_toReal hf'.ne]
  let a := fun n : ℕ => -((n : ℝ)+2)
  let b := fun n : ℕ => -(1/((n : ℝ)+2))
  let C := fun n : ℕ => Ico (a n) (b n)
  have hn (n : ℕ) : 0 < (n : ℝ)+2 := by positivity
  have hb0 (n : ℕ) : b n < 0 := neg_lt_zero.mpr (div_pos zero_lt_one (hn n))
  have hab (n : ℕ) : a n < b n := by
    dsimp [a,b]
    have H : 1/((n : ℝ)+2) < (n : ℝ)+2 := (div_lt_iff₀ (hn n)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hcov : Iio (0 : ℝ) = ⋃ n, C n := by
    ext t
    rw [mem_iUnion]
    constructor
    · intro ht
      have ht0 : t < 0 := ht
      obtain ⟨n,hn'⟩ := exists_nat_gt (max (-t) (1/(-t)))
      refine ⟨n,⟨?_,?_⟩⟩
      · change -((n : ℝ)+2) ≤ t
        linarith [(le_max_left (-t) (1/(-t))).trans_lt hn']
      · change t < -(1/((n : ℝ)+2))
        have hp := (div_lt_iff₀ (neg_pos.mpr ht0)).mp ((le_max_right (-t) (1/(-t))).trans_lt hn')
        have hd : 1/((n : ℝ)+2) < -t := (div_lt_iff₀ (hn n)).mpr (by nlinarith)
        linarith
    · rintro ⟨n,ht⟩
      exact ht.2.trans (hb0 n)
  intro s hs
  have hZ (n : ℕ) : ν (s∩C n)=0 := by
    have H := hsub (a n) (b n) (hab n) (hb0 n) hs
    rwa [Measure.restrict_apply' measurableSet_Ico] at H
  have hneg : ν (s∩Iio (0 : ℝ))=0 := by
    rw [hcov,inter_iUnion]
    exact measure_iUnion_null_iff.mpr hZ
  have hnon : ν (s∩Ici (0 : ℝ))=0 := measure_mono_null inter_subset_right hz
  have hsplit : s=(s∩Iio (0 : ℝ))∪(s∩Ici 0) := by
    rw [← inter_union_distrib_left,Iio_union_Ici,inter_univ]
  exact hsplit ▸ measure_union_null hneg hnon
