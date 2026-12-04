-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.mkC_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:02:10.370862+00:00
-- url     : https://prove2.me/submissions/73ee47e4-27de-474d-9c47-b41ebb3b1ddf

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}
namespace CrystallineSemistableComparison.Onto.FormUniqueness
theorem _root_.solution {n a : ℕ} (z z' : Cn (modF (AF q V)) n) (hz : InF q V a z) (hz' : InF q V a z') :
    mkC (z - z') (hz.sub hz') = mkC z hz - mkC z' hz' :=
  funext fun s => Subtype.ext (map_sub (Ideal.Quotient.mk ((s.obj (Fin.last n)).obj.pdPow ((a : ℤ) + 1).toNat))
    (z s : (s.obj (Fin.last n)).obj.B) (z' s))
end CrystallineSemistableComparison.Onto.FormUniqueness
