-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormCupProduct.lv_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:16:57.104217+00:00
-- url     : https://prove2.me/submissions/84195713-f8fc-4ae8-bc6f-b6251ecbcd78

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup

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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormCupProduct
open CrystallineSemistableComparison.Onto Pb HT
variable {K : Type} [Field K] {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {V : Z.Opens}
namespace CrystallineSemistableComparison.Onto.FormCupProduct
theorem _root_.solution (Λ : Lifts q V) {n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n) (x : Sec q V) :
    lv Λ s (Fin.last n) x = Λ.v _ x := by
  unfold lv
  rw [show (homOfLE (Fin.le_last (Fin.last n)) : Fin.last n ⟶ Fin.last n) = 𝟙 _ from rfl, s.map_id]
  rfl
end CrystallineSemistableComparison.Onto.FormCupProduct
