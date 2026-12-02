-- Prove2me | solution 1 for GlobalTheory.CechOne.map_cechPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:55:27.941327+00:00
-- url     : https://prove2.me/submissions/66692aca-72d1-4262-b5ac-5d4e657cc907

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.CechOne
theorem _root_.solution {Y X Y' X' : Scheme.{0}} (f : Y ⟶ X) (f' : Y' ⟶ X') (k k' : ℕ) {Z : Scheme.{0}} (x : Z ⟶ X)
    (y : Fin (k + 1) → (Z ⟶ Y)) (h : ∀ i, y i ≫ f = x) (x' : Z ⟶ X') (y' : Fin (k' + 1) → (Z ⟶ Y')) (h' : ∀ i, y' i ≫ f' = x')
    (M : (cech f).obj (op ⦋k⦌) ⟶ (cech f').obj (op ⦋k'⦌))
    (hM : WidePullback.lift (arrows := fun _ : Fin (k + 1) => yoneda.map f) (yoneda.map x) (fun i => yoneda.map (y i))
        (fun i => by rw [← yoneda.map_comp, h i]) ≫ M =
      WidePullback.lift (arrows := fun _ : Fin (k' + 1) => yoneda.map f') (yoneda.map x') (fun i => yoneda.map (y' i))
        (fun i => by rw [← yoneda.map_comp, h' i])) :
    M.app (op Z) (cechPt f k x y h) = cechPt f' k' x' y' h' := by
  unfold cechPt
  rw [← hM]
  rfl
end GlobalTheory.CechOne
