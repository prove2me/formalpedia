-- Prove2me | solution 1 for GlobalTheory.T.punctured_polydisc_open_connected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:04.482422+00:00
-- url     : https://prove2.me/submissions/aff21bce-1aad-4782-8799-439c870cd847

import Mathlib
import Definitions.hex_8f.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PuncturedPolydiscOpenConnected
import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_54.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PuncturedPolydiscOpenConnectedStatement
import Theorems.hex_37.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PunctShape_punct_open_connected_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n a : ℕ) (ρ : ℝ), 0 < ρ → IsOpen (punct n a ρ) ∧ IsPreconnected (punct n a ρ) ∧ (punct n a ρ).Nonempty := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.PunctShape.punct_open_connected_nonempty | exact GlobalTheory.CompanionTheory.Ar.Flat.PunctShape.punct_open_connected_nonempty | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.PunctShape.punct_open_connected_nonempty <;> assumption)
end _root_.GlobalTheory.T
