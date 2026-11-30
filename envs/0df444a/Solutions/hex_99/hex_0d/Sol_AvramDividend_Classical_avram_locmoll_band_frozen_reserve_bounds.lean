-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_frozen_reserve_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:40:01.846299+00:00
-- url     : https://prove2.me/submissions/711672aa-ddac-46cb-b4ed-aa62429fff82

import Mathlib
import Theorems.hex_c2.hex_06.Thm_AvramDividend_Classical_levyPath_bddAbove_Icc
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (H : ℝ≥0) :
    ∃ L : ℝ, 0 ≤ L ∧ x ∈ Icc (-L) L ∧ x - rightLimit D 0 ω ∈ Icc (-L) L ∧
      (∀ l r : ℝ≥0, l ≤ H → r ≤ H →
        x + X.X r ω - rightLimit D l ω ∈ Icc (-L) L) ∧
      (∀ r : ℝ≥0, r ≤ H → riskProcess X x D r ω ∈ Icc (-L) L) := by 
  obtain ⟨U,hU⟩ := levyPath_bddAbove_Icc X ω H
  obtain ⟨V,hV⟩ := levy_path_bddBelow_finite_horizon X H ω
  have hr := avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω
  have hdn : ∀ s : ℝ≥0, 0 ≤ D s ω := by
    intro s
    have h := hD.2.1 ω (show (0 : ℝ≥0) ≤ s from zero_le)
    change D 0 ω ≤ D s ω at h
    rwa [hD.1 ω] at h
  have hrl : ∀ s : ℝ≥0, 0 ≤ rightLimit D s ω :=
    fun s => (hdn s).trans (dividendStrategy_le_rightLimit D hD ω s)
  let L := |x| + |U| + |V| + rightLimit D H ω
  have hL : 0 ≤ L := by dsimp [L]; have hh := hrl H; positivity
  have hb : ∀ y d : ℝ, V ≤ y → y ≤ U → 0 ≤ d → d ≤ rightLimit D H ω →
      x + y - d ∈ Icc (-L) L := by
    intro y d hy hY hd hD'
    dsimp [L]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le V,
      le_abs_self U, abs_nonneg U, abs_nonneg V, hrl H]
  have hpath : ∀ r : ℝ≥0, r ≤ H → V ≤ X.X r ω ∧ X.X r ω ≤ U :=
    fun r h => ⟨hV ⟨r,h,rfl⟩,hU ⟨r,⟨zero_le,h⟩,rfl⟩⟩
  have hf : ∀ l r : ℝ≥0, l ≤ H → r ≤ H →
      x + X.X r ω - rightLimit D l ω ∈ Icc (-L) L :=
    fun l r hl hR => hb _ _ (hpath r hR).1 (hpath r hR).2 (hrl l) (hr hl)
  have hp : ∀ r : ℝ≥0, r ≤ H → riskProcess X x D r ω ∈ Icc (-L) L :=
    fun r hR => hb _ _ (hpath r hR).1 (hpath r hR).2 (hdn r)
      ((dividendStrategy_le_rightLimit D hD ω r).trans (hr hR))
  refine ⟨L,hL,?_,?_,hf,hp⟩
  · simpa only [riskProcess,X.X_zero,hD.1 ω,add_zero,sub_zero] using hp 0 zero_le
  · simpa only [X.X_zero,add_zero] using hf 0 0 zero_le zero_le
