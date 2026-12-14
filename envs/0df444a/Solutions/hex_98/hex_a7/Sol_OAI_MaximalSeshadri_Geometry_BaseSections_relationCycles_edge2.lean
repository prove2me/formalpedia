-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.BaseSections.relationCycles_edge2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:52:53.801368+00:00
-- url     : https://prove2.me/submissions/442eb9d2-0764-4f6a-8d53-90eef77f5a82

import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI.MaximalSeshadri.ModuleMayerVietoris
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.MaximalSeshadri.ModuleFlasque

lemma P2M_98a773d7_g1 {T : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{0})
    (U V W : Opens T) {N : SheafOfModules.{0} R} (f : freeOpen R W ⟶ N) :
    (biprod.inl ≫ tripleToRelations R U V W) ≫
      (kernel.ι (tripleG R U V W) ≫ biprod.desc 0 (biprod.desc 0 f)) = 0 := by
  rw [Category.assoc, ← Category.assoc (tripleToRelations R U V W)]
  simp [tripleToRelations, tripleD, Preadditive.sub_comp, Category.assoc]

lemma P2M_98a773d7_g2 {T : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{0})
    (U V W : Opens T) {N : SheafOfModules.{0} R} (f : freeOpen R W ⟶ N) :
    (biprod.inl ≫ biprod.inr ≫ tripleToRelations R U V W) ≫
      (kernel.ι (tripleG R U V W) ≫ biprod.desc 0 (biprod.desc 0 f)) =
      freeOpenMap R (homOfLE inf_le_right) ≫ f := by
  rw [Category.assoc, Category.assoc, ← Category.assoc (tripleToRelations R U V W)]
  simp [tripleToRelations, tripleD, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.neg_comp, Category.assoc]

lemma P2M_98a773d7_g3 {T : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{0})
    (U V W : Opens T) {N : SheafOfModules.{0} R} (f : freeOpen R W ⟶ N) :
    (biprod.inr ≫ biprod.inr ≫ tripleToRelations R U V W) ≫
      (kernel.ι (tripleG R U V W) ≫ biprod.desc 0 (biprod.desc 0 f)) =
      -(freeOpenMap R (homOfLE inf_le_right) ≫ f) := by
  rw [Category.assoc, Category.assoc, ← Category.assoc (tripleToRelations R U V W)]
  simp [tripleToRelations, tripleD, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.neg_comp, Category.assoc]

end OAI.MaximalSeshadri.ModuleMayerVietoris

namespace OAI

section

namespace MaximalSeshadri.Geometry.BaseSections
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames ModuleFlasque ModuleMayerVietoris MaximalSeshadri.Projective MaximalSeshadri.PlaneCech

variable {K : Type} [Field K] {X : Scheme.{0}}
attribute [local instance] OAI.MaximalSeshadri.Geometry.BaseSections.planeBoundariesLinear

attribute [local instance] OAI.MaximalSeshadri.Geometry.BaseSections.planeBoundariesFreeHomGroup

attribute [local instance] baseHomModule
variable (k : K →+* Γ(X,⊤)) {M : X.Modules} (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X)

theorem P2M_98a773d7_aux (x : ↥(planePair k s L 0 2 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 2))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 2) f = x.val) :
    relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f)) = edgeBC _ _ _ x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change homChart k L.sheaf (le_inf (planeTriple_le s 0) (planeTriple_le s 1))
      ((biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫
        (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0
          (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f))) = 0
    exact (congrArg (homChart k L.sheaf (le_inf (planeTriple_le s 0) (planeTriple_le s 1)))
      (P2M_98a773d7_g1 X.ringCatSheaf _ _ _ f)).trans (map_zero _)
  · apply Prod.ext
    · apply Subtype.ext
      change homChart k L.sheaf (le_inf (planeTriple_le s 0) (planeTriple_le s 2))
        ((biprod.inl (C := SheafOfModules X.ringCatSheaf) ≫
          biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫
        (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0
          (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f))) = x.val
      exact ((congrArg (homChart k L.sheaf (le_inf (planeTriple_le s 0) (planeTriple_le s 2)))
        (P2M_98a773d7_g2 X.ringCatSheaf _ _ _ f)).trans
        (homChart_natural k L.sheaf _ _ f)).trans hf
    · apply Subtype.ext
      change homChart k L.sheaf (le_inf (planeTriple_le s 1) (planeTriple_le s 2))
        ((biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫
          biprod.inr (C := SheafOfModules X.ringCatSheaf) ≫ planeRelPi s) ≫
        (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0
          (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f))) = -x.val
      exact ((congrArg (homChart k L.sheaf (le_inf (planeTriple_le s 1) (planeTriple_le s 2)))
        (P2M_98a773d7_g3 X.ringCatSheaf _ _ _ f)).trans
        ((map_neg _ _).trans (congrArg Neg.neg (homChart_natural k L.sheaf _ _ f)))).trans
        (congrArg Neg.neg hf)

end
end MaximalSeshadri.Geometry.BaseSections
end
end OAI

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.MaximalSeshadri OAI.MaximalSeshadri.Geometry OAI.MaximalSeshadri.Geometry.BaseSections
open OAI.MaximalSeshadri.Frames OAI.MaximalSeshadri.ModuleFlasque OAI.MaximalSeshadri.ModuleMayerVietoris
  OAI.MaximalSeshadri.Projective OAI.MaximalSeshadri.PlaneCech

attribute [local instance] OAI.MaximalSeshadri.Geometry.BaseSections.planeBoundariesLinear

attribute [local instance] OAI.MaximalSeshadri.Geometry.BaseSections.planeBoundariesFreeHomGroup

attribute [local instance] OAI.MaximalSeshadri.Geometry.BaseSections.baseHomModule

theorem solution {K : Type} [Field K] {X : Scheme.{0}} (k : K →+* Γ(X,⊤)) {M : X.Modules}
    (s : Fin 3 → (O X ⟶ M)) (L : LineBundle X)
    (x : ↥(planePair k s L 0 2 ⊓ planePair k s L 1 2))
    (f : BaseHom k (freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s 2))) L.sheaf)
    (hf : homChart k L.sheaf (planeTriple_le s 2) f = x.val) :
    relationCycles k s L (planeRelIota s ≫ biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 (biprod.desc (C := SheafOfModules X.ringCatSheaf) 0 f)) = edgeBC _ _ _ x := by
  exact OAI.MaximalSeshadri.Geometry.BaseSections.P2M_98a773d7_aux k s L x f hf
