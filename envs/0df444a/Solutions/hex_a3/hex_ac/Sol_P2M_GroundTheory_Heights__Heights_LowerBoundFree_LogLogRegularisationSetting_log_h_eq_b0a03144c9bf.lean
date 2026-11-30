-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_log_h_eq_b0a03144c9bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:48:26.811444+00:00
-- url     : https://prove2.me/submissions/92c8635c-1fb0-4a87-bad4-2426e8beafd6

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_ba.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRefAlongSheet
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_31.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuSheetLeviNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace LogLogRegularisationSetting
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)}
    {n : ℕ} {M : CxModel P n} {Xo : Set ((Σ k, ι k) → ℂ)} {A : HermLine ι} (S : LogLogRegularisationSetting M Xo A)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) (hY : M.proj z ∈ S.R.Yo) :
    Real.log (A.h z) = S.R.ph (M.proj z) + Real.log (S.ref.h z) := by
  obtain ⟨z', ⟨hz'o, hz'⟩, hp⟩ := S.Yo_sub _ hY
  obtain ⟨c, hc, rfl⟩ := (M.fibre z' hz' _ hz).1 hp
  have hph := S.ph_eq z' ⟨hz'o, hz'⟩ (by rw [hp]; exact hY)
  have hA : A.h (torusSmul c z') = (∏ k, ‖c k‖ ^ A.a k) * A.h z' := A.smul c z' hc
  have hR : S.ref.h (torusSmul c z') = (∏ k, ‖c k‖ ^ A.a k) * S.ref.h z' := by
    rw [← S.ref_deg]; exact S.ref.smul c z' hc
  have hpos : 0 < ∏ k, ‖c k‖ ^ A.a k := Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.2 (hc k)) _
  rw [hA, hR, Real.log_mul hpos.ne' (A.pos z' hz'.1).ne', Real.log_mul hpos.ne' (S.ref.pos z' hz'.1).ne', ← hp,
    hph]
  ring
end LogLogRegularisationSetting
end GroundTheory.Heights₂.Heights.LowerBoundFree
