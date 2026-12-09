-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreNoPositiveJumpsReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:41.647488+00:00
-- url     : https://prove2.me/submissions/f5501081-59aa-4d85-affc-3dfc7f794373

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (ω : Ω) (t l : ℝ) (ht : 0 < t)
    (h : Tendsto (fun u : ℝ => if u < 0 then 0 else L.X u.toNNReal ω) (𝓝[<] t) (𝓝 l)) :
    L.X t.toNNReal ω ≤ l := by
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hC : (t.toNNReal:ℝ)=t := Real.coe_toNNReal _ ht.le
  have hT : Tendsto (fun u : ℝ≥0 => (u:ℝ)) (𝓝[<] t.toNNReal) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [hC] using
        (NNReal.continuous_coe.continuousAt (x:=t.toNNReal)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hh : (s:ℝ)<(t.toNNReal:ℝ) := by exact_mod_cast (show s<t.toNNReal from hs)
      simpa only [mem_Iio,hC] using hh
  have H := h.comp hT
  have He : (fun u : ℝ≥0 => (if (u:ℝ) < 0 then 0 else L.X (u:ℝ).toNNReal ω)) =
      (fun u => L.X u ω) := by
    funext u
    simp only [not_lt.mpr u.coe_nonneg,if_false,Real.toNNReal_coe]
  change Tendsto _ (𝓝[<] t.toNNReal) (𝓝 l) at H
  exact L.noPosJumps ω _ l ht' (by simpa only [Function.comp_def,He] using H)
