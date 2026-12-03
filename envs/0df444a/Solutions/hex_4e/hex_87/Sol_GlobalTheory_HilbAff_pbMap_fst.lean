-- Prove2me | solution 1 for GlobalTheory.HilbAff.pbMap_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:32:43.090752+00:00
-- url     : https://prove2.me/submissions/6330e426-eb36-4506-bed6-8e9c1320e3eb

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
import Theorems.hex_7f.hex_95.Thm_GlobalTheory_HilbAff_functor_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}
namespace GlobalTheory.HilbAff
theorem _root_.solution {T T' : Scheme.{0}} (a : T' ⟶ T) (y : (functor A B r).obj (op T)) :
    pbMap a y ≫ y.2.1.subschemeι ≫ pullback.fst _ y.1 =
      ((functor A B r).map a.op y).2.1.subschemeι ≫ pullback.fst _ ((functor A B r).map a.op y).1 := by
  change ((y.2.1.comapIso (bc A B y.1 a)).hom ≫ pullback.snd _ _) ≫
      y.2.1.subschemeι ≫ pullback.fst _ y.1 =
      (y.2.1.comap (bc A B y.1 a)).subschemeι ≫ pullback.fst _ (a ≫ y.1)
  simp only [Category.assoc]
  rw [← pullback.condition_assoc, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  congr 1
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
end GlobalTheory.HilbAff
