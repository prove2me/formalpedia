-- Prove2me | solution 1 for PositivityTheory.Xgn.SmallPotentialLimit.line_samePot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:30:30.158707+00:00
-- url     : https://prove2.me/submissions/76d89986-6c0f-4f7c-b086-c90ff783efd5

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_70.hex_10.Thm_PositivityTheory_Xgn_SmallPotentialLimit_log_sub_orbit
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {D : ℕ} {σ : Type} {S : AnSys D σ}
  {P : Ideal (MRing ι)} (Re : Realis S P)
namespace PositivityTheory.Xgn.SmallPotentialLimit
theorem _root_.solution (a : σ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ S.t₀) :
    SamePot Re.R.A Set.univ (potOf Re.R (Re.line a t)) ((S.potT a t).pullback Re.π Re.holo.1) := by
  intro x hx
  obtain ⟨V, hV, hxV, G, hG, hGe⟩ := Re.ref_pot a x hx
  refine ⟨V ∩ Re.R.U x, hV.inter (Re.R.isOpen_U x), ⟨hxV, Re.R.mem_U x⟩, G,
    fun j => (hG j).mono fun y hy => ⟨hy.1, hy.2.1⟩, fun y hy => ?_⟩
  have e1 := hGe y hy.1
  have e2 := log_sub_orbit (Re.line_deg a t) (Re.R.mem y y (Re.R.mem_U y)).1
    (Re.R.compat x y y ⟨hy.2, Re.R.mem_U y⟩)
  have e3 := Re.line_eq a t h0 h1 y
  change Real.log ((Re.ref a).h (Re.R.lift x y)) - (S.th a).φ (Re.π x) (Re.π y) = _ at e1
  change Real.log ((Re.line a t).h (Re.R.lift x y)) -
    ((S.th a).φ (Re.π x) (Re.π y) + S.phT a t (Re.π y)) = _
  linarith
end PositivityTheory.Xgn.SmallPotentialLimit
