-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormCupProduct.term_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:16:58.127165+00:00
-- url     : https://prove2.me/submissions/833f7967-c09d-48dd-a06f-cdbd5ff11acc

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
theorem _root_.solution (Λ : Lifts q V) {a n : ℕ}
    (f : CH.Cn (Pb.sq ((thFil (smFun Z q) (a : ℤ)).res (inU q V).ι) ((thFil (smFun Z q) ((a : ℤ) + 1)).res (inU q V).ι)) a) (x₀ : Sec q V) (x : Fin a → Sec q V)
    (hf : ∀ s, (show sqM ((thFil (smFun Z q) (a : ℤ)).res (inU q V).ι)
      ((thFil (smFun Z q) ((a : ℤ) + 1)).res (inU q V).ι) _ from f s).1 = Ideal.Quotient.mk _ (Λ.form x₀ x s))
    (s : ComposableArrows (inU q V).FullSubcategory n) (e : Fin (a + 1) → Fin (n + 1)) (he : Monotone e) :
    CH.term _ s f e he = sqMk (thFil (smFun Z q) (a : ℤ)) (thFil (smFun Z q) ((a : ℤ) + 1))
      ((s.map (homOfLE (Fin.le_last (e (Fin.last a))))).hom.φ (Λ.form x₀ x (he.functor ⋙ s)))
      ((thFil (smFun Z q) (a : ℤ)).map_mem (s.map (homOfLE (Fin.le_last (e (Fin.last a))))).hom
        (form_mem Λ (he.functor ⋙ s) x₀ x)) := by
  apply Subtype.ext
  exact congrArg (Ideal.quotientMap ((thFil (smFun Z q) ((a : ℤ) + 1)).S (s.obj (Fin.last n)).obj)
    (s.map (homOfLE (Fin.le_last (e (Fin.last a))))).hom.φ
    (fun z hz => (thFil (smFun Z q) ((a : ℤ) + 1)).map_mem (s.map (homOfLE (Fin.le_last (e (Fin.last a))))).hom hz))
    (hf (he.functor ⋙ s))
end CrystallineSemistableComparison.Onto.FormCupProduct
