-- Prove2me | solution 1 for GlobalTheory.Et.Small.nonempty_equiv_ellAdicCohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:58:14.978399+00:00
-- url     : https://prove2.me/submissions/f6637a61-c0d5-49d8-bbbb-e82cc3b11c7b

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Theorems.hex_a0.hex_ee.Thm_GlobalTheory_Et_Small_nonempty_ext_equiv
import Theorems.hex_a5.hex_b6.Thm_GlobalTheory_Et_Small_good_restrict
import Theorems.hex_b4.hex_a1.Thm_GlobalTheory_Et_Small_freeOnEquiv_comp
import Theorems.hex_d4.hex_b3.Thm_GlobalTheory_Et_Small_isSheaf_coefPre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
variable (R : Type) [CommRing R]
variable [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.Et.Small
theorem _root_.solution (l : ℕ) [Fact l.Prime] (X : Scheme.{0}) (n : ℕ) :
    Nonempty (H ℤ_[l] n X ≃+ X.EllAdicCohomology l n) := by
  let i : (restrict ℤ_[l] X).obj (coef ℤ_[l]) ≅
      (sheafCompose _ AddCommGrpCat.uliftFunctor.{1}).obj (X.ellAdicSheaf l) :=
    ((restrict ℤ_[l] X).mapIso (sheafificationIso ⟨coefPre ℤ_[l], isSheaf_coefPre ℤ_[l]⟩)).symm ≪≫ Iso.refl _
  let e' (G : Sheaf (Scheme.ProEt.topology X) Ab.{1}) :
      ((constantSheaf _ Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ G) ≃ G.obj.obj (op (Scheme.ProEt.mk (𝟙 X))) :=
    ((constantSheafAdj _ Ab.{1} (isTerminalId X)).homEquiv _ G).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv
  have he' {G G' : Sheaf (Scheme.ProEt.topology X) Ab.{1}} (g : _ ⟶ G) (f : G ⟶ G') :
      e' G' (g ≫ f) = f.hom.app _ (e' G g) := rfl
  refine nonempty_ext_equiv.{1, 1} (restrict ℤ_[l] X) (good_restrict _ X)
    (fun F => (freeOnEquiv ℤ_[l] X F).trans (e' ((restrict ℤ_[l] X).obj F)).symm) ?_ n _ _ i
  intro F G g f
  apply (e' _).injective
  rw [he']
  simp only [Equiv.trans_apply]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact freeOnEquiv_comp _ X g f
end GlobalTheory.Et.Small
