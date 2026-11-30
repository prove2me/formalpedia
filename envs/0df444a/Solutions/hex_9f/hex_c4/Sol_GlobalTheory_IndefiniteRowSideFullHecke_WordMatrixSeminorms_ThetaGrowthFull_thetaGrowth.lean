-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.ThetaGrowthFull.thetaGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:29.231469+00:00
-- url     : https://prove2.me/submissions/5fe141d9-8763-4838-b828-68f41a953800

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.MixModel GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
namespace ThetaGrowthFull
theorem _root_.solution (h : ThetaGrowthFull) : ThetaGrowth := fun deg n =>
  let ⟨A, d, H⟩ := h deg n
  ⟨A, d, fun D hD S T hn ψ χS χT om ho θ hθ μ 𝓕 hμ => (H D hD S T hn ψ χS χT om ho θ hθ μ 𝓕 hμ).1⟩
end ThetaGrowthFull
end GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
