-- Prove2me | solution 1 for GlobalTheory.ParHecke.CosetSubL.exists_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:36:24.99211+00:00
-- url     : https://prove2.me/submissions/a5d8cf35-d605-4a18-9650-3691a35dca9e

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSubL
namespace GlobalTheory.ParHecke.CosetSubL
theorem _root_.solution (F : Type) [Field F] (n : Type) [Fintype n] [DecidableEq n] (U : Submodule F (n → F)) :
    ∃ M : Matrix n n F, LinearMap.range M.mulVecLin = U := by
  obtain ⟨U', hU⟩ := U.exists_isCompl
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ Submodule.projectionOnto U U' hU), ?_⟩
  rw [← toLin'_apply', toLin'_toMatrix', LinearMap.range_comp, Submodule.range_projectionOnto, Submodule.map_subtype_top]
end GlobalTheory.ParHecke.CosetSubL
