-- Prove2me | solution 1 for GlobalTheory.FinVolModes.Covers.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:16.857864+00:00
-- url     : https://prove2.me/submissions/2b64831f-ead8-42a5-8837-6c7ae95a5b5b

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_bd.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_CMTypeLowModes
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_2f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsInvariantGe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinVolModes
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.CMTypeLowModes (IsInvariant TwoBounds PointBound NoModesBelow LowModes Inputs)
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FinVolModes
namespace Covers
theorem _root_.solution {X : Data E r} {x y z : Frame X.Ψ r} (h : Covers X x y) (h' : Covers X y z) :
    Covers X x z := by
  refine ⟨h'.1, h'.2.1.trans h.2.1, fun ξ hξ => ?_⟩
  obtain ⟨ξ1, h1, e1⟩ := h.2.2 ξ hξ
  obtain ⟨ξ2, h2, e2⟩ := h'.2.2 ξ1 h1
  exact ⟨ξ2, h2, e2.trans e1⟩
end Covers
end GlobalTheory.FinVolModes
