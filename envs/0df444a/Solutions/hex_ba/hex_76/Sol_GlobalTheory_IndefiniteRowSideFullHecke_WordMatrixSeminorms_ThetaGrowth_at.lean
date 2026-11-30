-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.ThetaGrowth.at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:29.832459+00:00
-- url     : https://prove2.me/submissions/8897ed9d-2386-41b6-80ef-4b898732c6f5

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
namespace ThetaGrowth
theorem _root_.solution (h : ThetaGrowth) (D : D7) : ThetaGrowthAt D := fun n =>
  let ⟨A, d, H⟩ := h _ n
  ⟨A, d, H D rfl⟩
end ThetaGrowth
end GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
