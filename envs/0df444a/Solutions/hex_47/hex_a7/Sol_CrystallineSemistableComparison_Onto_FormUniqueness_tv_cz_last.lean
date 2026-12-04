-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.tv_cz_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:39.941422+00:00
-- url     : https://prove2.me/submissions/a71236d8-dd2d-4901-b38c-20f34a52cd93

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
theorem _root_.solution {m : ℕ} (v : ∀ T : (inU q V).FullSubcategory, T.obj.B) (s : ComposableArrows (inU q V).FullSubcategory m) :
    (tv (AF q V) s (cz v) (fun _ => Fin.last m) monotone_const : (s.obj (Fin.last m)).obj.B) = v (s.obj (Fin.last m)) := by
  have e : s.map (homOfLE (Fin.le_last (Fin.last m))) = 𝟙 _ := by rw [← s.map_id]; rfl
  show (s.map (homOfLE (Fin.le_last (Fin.last m)))).hom.φ (v (s.obj (Fin.last m))) = _
  rw [e]
  rfl
end CrystallineSemistableComparison.Onto.FormUniqueness
