-- Prove2me | solution 1 for Mata2024.Bridges.runningSupRightFlatAtPositiveDrawdown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:47:42.156138+00:00
-- url     : https://prove2.me/submissions/87478179-68c4-4f28-93d0-12d731813b82

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (hZero : X 0 = 0) (t : ℝ≥0)
    (ht : X t < LevyExtrema.SBA.runSup X t) :
    ∃ u>t, LevyExtrema.SBA.runSup X u = LevyExtrema.SBA.runSup X t := by
  let S := LevyExtrema.SBA.runSup X
  have he : ∀ᶠ u in 𝓝[Ici t] t, X u < S t :=
    (hX t).1.tendsto.eventually (Iio_mem_nhds ht)
  have he' : ∀ᶠ u in 𝓝[>] t, X u < S t :=
    he.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨v,hv,hXv⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp he'
  obtain ⟨u,htu,huv⟩ := exists_between (show t<v from hv)
  have H := Noba2021.Bridges.runningSupForCadlag X hX hZero
  refine ⟨u,htu,le_antisymm ?_ (H.1 htu.le)⟩
  apply csSup_le
  · exact ⟨X 0,⟨0,⟨le_rfl,bot_le⟩,rfl⟩⟩
  · rintro _ ⟨s,hs,rfl⟩
    by_cases h : s ≤ t
    · exact ((H.2.1 s).1).trans (H.1 h)
    · exact (hXv ⟨lt_of_not_ge h,hs.2.trans_lt huv⟩).le
