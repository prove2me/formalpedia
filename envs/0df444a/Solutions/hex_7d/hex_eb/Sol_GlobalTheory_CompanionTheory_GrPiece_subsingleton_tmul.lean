-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrPiece.subsingleton_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:09:11.892818+00:00
-- url     : https://prove2.me/submissions/b5a69d97-c9b3-491b-ab54-de24500eb9f3

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_49.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingTensorFiltrationStatement
import Definitions.hex_8f.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplitRangeIsoOfInterval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrPiece
namespace GlobalTheory.CompanionTheory.GrPiece
theorem _root_.solution {O N M : Type} [CommRing O] [AddCommGroup N] [Module O N] [AddCommGroup M] [Module O M]
    [Subsingleton M] (y : N ⊗[O] M) : y = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => rfl
  | tmul n x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]
end GlobalTheory.CompanionTheory.GrPiece
