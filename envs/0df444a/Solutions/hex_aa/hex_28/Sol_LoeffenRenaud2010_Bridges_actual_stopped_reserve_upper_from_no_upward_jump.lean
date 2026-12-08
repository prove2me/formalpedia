-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_stopped_reserve_upper_from_no_upward_jump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:23:27.617135+00:00
-- url     : https://prove2.me/submissions/69674397-620c-4890-827b-415a5ebb977f

import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (x B : ℝ) (hx : x ≤ B) (w : Ω) (s : ℝ≥0)
    (hPre : ∀ t < s, x+X.X t w ≤ B) :
    (if s = 0 then x-rightLimit D 0 w else riskProcess X x D s w) ≤ B := by
  by_cases hs : s = 0
  · have H := dividendStrategy_le_rightLimit D hD w 0
    rw [hD.1 w] at H
    simpa [hs] using (sub_le_self x H).trans hx
  · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
    obtain ⟨l,hl⟩ := X.leftLim w s hpos
    have Hlim : Tendsto (fun t => x+X.X t w) (𝓝[<] s) (𝓝 (x+l)) :=
      (tendsto_const_nhds (x := x)).add hl
    haveI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
    have Hle : x+l ≤ B := by
      apply le_of_tendsto Hlim
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hPre t ht
    have HD : D s w ≥ 0 := by
      have hh := hD.2.1 w (show (0:ℝ≥0) ≤ s from zero_le)
      change D 0 w ≤ D s w at hh
      simpa only [hD.1 w] using hh
    have hX := X.noPosJumps w s l hpos hl
    simp only [if_neg hs,riskProcess]
    linarith
