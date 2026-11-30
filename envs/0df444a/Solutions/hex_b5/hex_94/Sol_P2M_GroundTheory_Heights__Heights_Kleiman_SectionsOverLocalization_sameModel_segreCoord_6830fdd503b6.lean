-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_segreCoord_6830fdd503b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:37.161604+00:00
-- url     : https://prove2.me/submissions/64ac2a0a-7edd-47f8-875d-205506822d13

import Mathlib
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
import Definitions.hex_c2.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreCoordNeZeroIff
import Theorems.hex_b6.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_ne_zero_iff_18204be8cc08
import Theorems.hex_17.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_segre_0e1d3364c6a4
import Theorems.hex_45.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_of_charts_c460d97d9504


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
variable (R : Type) [CommRing R] [Algebra R Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (y : (Σ k, ι k) → Ω) :
    IndefiniteRowSideFullHecke.Kleiman2.SameModel R y (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (segreCoord y)) := by
  apply sameModel_of_charts
  · intro c hc
    refine ⟨fun _ => c, fun _ => (segreCoord_ne_zero_iff y c).mpr hc, chartRingOver_segre R y c hc⟩
  · intro c' hc'
    have hc : ∀ k, y ⟨k, c' () k⟩ ≠ 0 := (segreCoord_ne_zero_iff y (c' ())).mp (hc' ())
    exact ⟨c' (), hc, chartRingOver_segre R y (c' ()) hc⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
