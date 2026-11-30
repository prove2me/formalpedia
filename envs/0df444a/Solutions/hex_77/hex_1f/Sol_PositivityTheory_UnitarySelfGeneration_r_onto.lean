-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.r_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:14.434347+00:00
-- url     : https://prove2.me/submissions/d874e92b-4a67-42a3-b064-ada34b9ad9a5

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_d0.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNonvanishingDense
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_d2.hex_b8.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NonvanishingDense
import Theorems.hex_68.hex_92.Thm_PositivityTheory_UnitarySelfGeneration_nonvanishing_dense
import Theorems.hex_96.hex_8a.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_continuousAt
import Theorems.hex_d6.hex_9c.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_isClosed_minors
import Theorems.hex_61.hex_ca.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_minors_of_so
import Theorems.hex_92.hex_5c.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_of_minors
import Theorems.hex_61.hex_a3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open HolomorphicMinorCharts
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (e : ℕ) (R : AnLogRes P J e), IsArithVar P (e + 1) → ∀ z ∈ mcPts P, ∃ x, SameOrbit (R.lift x x) z := by
  intro K _ ι _ P J e R hP z hz
  obtain ⟨f, hfJ, hfP⟩ := Set.not_subset.mp R.nondeg
  have hcl := isClosed_minors (U := R.U) (lam := R.lift) (V := fun _ : (Σ k, ι k) → ℂ => Set.univ)
    (mu := fun _ w => w) (fun x => ⟨R.isOpen_U x, R.mem_U x⟩)
    (fun x p => holo_continuousAt (R.holo x p) (R.mem_U x)) R.compat (fun _ => ⟨isOpen_univ, trivial⟩)
    (fun y p => (continuous_apply p).continuousAt) (fun _ _ w _ => so_refl w)
  have hc := isClosedMap_snd_of_compactSpace _ hcl
  have h1 := nonvanishing_dense K ι P (e + 1) f hP hfP hz
  have h2 := closure_minimal (fun w hw => by
    obtain ⟨x, hx⟩ := R.surj w hw.1 fun hJ => hw.2 (hJ.2 f hfJ)
    exact ⟨(x, w), minors_of_so hx, rfl⟩) hc h1
  obtain ⟨⟨x, w⟩, hx, rfl⟩ := h2
  exact ⟨x, so_of_minors hx (R.mem x x (R.mem_U x)).1 hz.1⟩
end PositivityTheory.UnitarySelfGeneration
