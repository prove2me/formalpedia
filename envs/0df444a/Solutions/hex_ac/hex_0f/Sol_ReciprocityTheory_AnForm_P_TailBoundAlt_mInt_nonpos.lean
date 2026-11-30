-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailBoundAlt.mInt_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:17.691128+00:00
-- url     : https://prove2.me/submissions/ffe2eaca-fed6-4bab-8b38-7848eac63866

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Theorems.hex_59.hex_ea.Thm_ReciprocityTheory_AnForm_M_locDens_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt
namespace ReciprocityTheory.AnForm.P.TailBoundAlt
theorem _root_.solution {d : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (B : FinHolAtlas d Y) (Ψ : Fin d → LocPot Y) (hΨ : ∀ i, IsPotential B (Ψ i))
    (hΨp : ∀ i, IsPsh B (Ψ i)) (g : Y → ℝ) (hg : Continuous g) (hg0 : ∀ y, g y ≤ 0) :
    mInt B Ψ g ≤ 0 := by
  unfold mInt
  split_ifs with hne
  · unfold integralWith
    refine Finset.sum_nonpos fun j _ => ?_
    refine MeasureTheory.integral_nonpos_of_ae
      (Filter.Eventually.mono
        (MeasureTheory.ae_restrict_mem (B.chart j).open_target.measurableSet) fun y hy => ?_)
    have h1 := hne.some.nonneg j ((B.chart j).symm y)
    have h2 := locDens_nonneg B Ψ hΨ hΨp j hy
    have h3 := hg0 ((B.chart j).symm y)
    show _ * _ * _ ≤ (0 : ℝ)
    nlinarith [mul_nonneg h1 h2]
  · exact le_rfl
end ReciprocityTheory.AnForm.P.TailBoundAlt
