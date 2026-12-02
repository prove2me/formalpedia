-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormCupProduct.form_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:34.694079+00:00
-- url     : https://prove2.me/submissions/a46acfa7-f596-4117-80a4-af4d58a51c22

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
import Theorems.hex_05.hex_64.Thm_P2M_CrystallineSemistableComparison_Onto_FormCupProduct_comp___416d4679a8d6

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
theorem _root_.solution (Λ : Lifts q V) {m n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n)
    (e : Fin (m + 1) → Fin (n + 1)) (he : Monotone e) (x₀ : Sec q V) (x : Fin m → Sec q V) :
    (s.map (homOfLE (Fin.le_last (e (Fin.last m))))).hom.φ (Λ.form x₀ x (he.functor ⋙ s)) =
      lv Λ s (e (Fin.last m)) x₀ * ∏ k : Fin m, (lv Λ s (e k.succ) (x k) - lv Λ s (e k.castSucc) (x k)) := by
  rw [Lifts.form, map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sub]
  congr 1
  · exact comp_φ s (he (Fin.le_last k.succ)) (Fin.le_last _) _
  · exact comp_φ s (he (Fin.le_last k.castSucc)) (Fin.le_last _) _
end CrystallineSemistableComparison.Onto.FormCupProduct
