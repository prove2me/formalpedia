-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:01:22.154526+00:00
-- url     : https://prove2.me/submissions/e1910e31-303f-45ed-97f8-f2e79eda5dbe

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_e4.hex_7f.Def_WeilConjectures_CurveTrace_ExtendPullbackMapCompIso
import Definitions.hex_80.hex_b3.Def_WeilConjectures_CurveTrace_ExtendPullbackMapNaturality
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_a1.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality_left`

SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, 3.4 (Godement resolution) (naturality of the resolution in the sheaf and along isomorphisms). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  (S : C ⥤ E) (T : C ⥤ D) (R : D ⥤ E) [S.Additive] [T.Additive] [R.Additive]
  (α : S ⟶ T ⋙ R) (K : CochainComplex C ℕ) (L : CochainComplex D ℕ)
  (b : (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶ L)

/-- `mapExtendIso_pullbackMap`, in the shape of a strict pullback and of its natural-number
complex map: both sides carry the composition isomorphism of `T ⋙ R`. -/
theorem mapExtendIso_pullbackMap_compIso :
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
          (K.extend ComplexShape.embeddingUpNat) ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (ComplexShape.up ℤ)).app
          (K.extend ComplexShape.embeddingUpNat)).inv ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map (mapExtendIso T K).hom ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendMap b ComplexShape.embeddingUpNat)) ≫ (mapExtendIso R L).hom =
    (mapExtendIso S K).hom ≫ extendMap
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (ComplexShape.up ℕ)).app K).inv ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map b) ComplexShape.embeddingUpNat := by
  have h := mapExtendIso_pullbackMap S T R α K L b
  rw [mapComplexComp_refl_inv_preadditive, mapComplexComp_refl_inv_preadditive]
  erw [Category.id_comp, Category.id_comp]
  simpa only [Category.assoc] using h

end WeilConjectures.CurveTrace

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (F : SmallEtaleAbelianSheaf Y)

set_option maxHeartbeats 400000 in
theorem strictSectionsPullback_extend_square :
    (strictSectionsPullback f F).hom ≫
      (mapExtendIso (CompactSupportModel.sectionsFunctor (X := X))
        (Normalized.complex X ((smallEtalePullback f).obj F))).hom =
    (mapExtendIso (CompactSupportModel.sectionsFunctor (X := Y)) (Normalized.complex Y F)).hom ≫
      extendMap (natSectionsPullback f F) ComplexShape.embeddingUpNat :=
  mapExtendIso_pullbackMap_compIso (CompactSupportModel.sectionsFunctor (X := Y))
    (smallEtalePullback f) (CompactSupportModel.sectionsFunctor (X := X)) (sectionsPullback f)
    (Normalized.complex Y F) (Normalized.complex X ((smallEtalePullback f).obj F))
    (normalizedComplexBaseChange f F)

end WeilConjectures.CurveTrace.Godement

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {F H : SmallEtaleAbelianSheaf Y} (u : F ⟶ H)
set_option maxHeartbeats 800000 in
/-- **Naturality of the strict section pullback, left half** (SGA 4 XII 3.4): the map induced by `u` followed by the
strict pullback along `f`, composed with the extension isomorphism, equals the extension isomorphism followed by the
extended map of `u` on section complexes and the pullback of sections. -/
theorem _root_.solution :
    (((CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap ((Normalized.complexFunctor Y).map u) ComplexShape.embeddingUpNat) ≫
        (strictSectionsPullback f H).hom) ≫ (mapExtendIso (CompactSupportModel.sectionsFunctor (X := X)) (Normalized.complex X ((smallEtalePullback f).obj H))).hom =
      (mapExtendIso (CompactSupportModel.sectionsFunctor (X := Y)) (Normalized.complex Y F)).hom ≫
        extendMap ((Normalized.natSectionsFunctor Y).map u ≫ natSectionsPullback f H)
          ComplexShape.embeddingUpNat := by
  rw [Category.assoc, strictSectionsPullback_extend_square, ← Category.assoc,
    mapExtendIso_naturality (CompactSupportModel.sectionsFunctor (X := Y)) (K := Normalized.complex Y F) (L := Normalized.complex Y H)
      ((Normalized.complexFunctor Y).map u), Category.assoc, ← extendMap_comp]
  rfl

end WeilConjectures.CurveTrace.Godement
