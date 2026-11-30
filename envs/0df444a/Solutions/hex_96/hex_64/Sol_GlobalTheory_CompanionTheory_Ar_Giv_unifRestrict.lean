-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.unifRestrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:39.296778+00:00
-- url     : https://prove2.me/submissions/2f4ed44b-c8e3-4349-8bdc-518330ce33ef

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_96.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_exists_sliceAtlas
import Theorems.hex_a4.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_slice_posPot
import Theorems.hex_d3.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_coord_of_mem
import Theorems.hex_d3.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_slice_snc
import Theorems.hex_8a.hex_a6.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_isClosed_divisorComponent
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Restrict ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : UnifRestrictStatement := by
  intro e X _ _ _ A Θ L s n m W hΘ hpos hL hs L' v Dg hL' hv hsv hsnc
  have hcl : IsClosed Dg := isClosed_divisorComponent A L' v ![1] ![Dg] hsv 0
  haveI : CompactSpace Dg := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨B, hB, hch⟩ := exists_sliceAtlas A Dg (fun p => by
    obtain ⟨ψ, hc, hp, -, σ, -, hW, -⟩ := hsv p.1
    obtain ⟨i, -, hi⟩ := coord_of_mem hW 0 (x := p.1) p.2 hp
    exact ⟨ψ, i, hc, hp, hi⟩)
  exact ⟨B, hB, n, m, fun k => Subtype.val ⁻¹' W k, isPotentialPullback A B _ hB Θ hΘ,
    slice_posPot A Dg B hB hch Θ hΘ hpos, slice_snc A L L' s v m W Dg B hB hch hs hsv hsnc⟩
end GlobalTheory.CompanionTheory.Ar.Giv
