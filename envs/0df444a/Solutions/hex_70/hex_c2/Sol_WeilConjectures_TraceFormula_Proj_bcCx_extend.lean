-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.bcCx_extend
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:55.32289+00:00
-- url     : https://prove2.me/submissions/633ac434-d162-4f47-8bb9-d037f1d29a3c

import Mathlib
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.bcCx_extend`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi0

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi0

section Zero

variable {X Y X' Y' : Scheme.{u}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
  {F : SmallEtaleAbelianSheaf Y}
  (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

end Zero

section Int

variable {X Y X' Y' : Scheme.{0}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
  {F : SmallEtaleAbelianSheaf Y}
  (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

set_option maxHeartbeats 800000 in
/-- Base change of complexes and extension from N to Z -/
theorem _root_.solution :
    (bcCx h R.cochainComplex ≫ (cxPush f').map (ψZ (smallEtalePullback g') R R' ψ)) ≫
        mExt₂ R' =
      mExt₁ R ≫ HomologicalComplex.extendMap (betaBC h R R' ψ) ComplexShape.embeddingUpNat := by
  apply HomologicalComplex.hom_ext
  intro i'
  by_cases hi : ∃ i, ComplexShape.embeddingUpNat.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    simp only [HomologicalComplex.comp_f, bcCx_f, Functor.mapHomologicalComplex_map_f,
      extendMapG_f _ _ _ rfl, HomologicalComplex.extendMap_f _ _ rfl, HomologicalComplex.id_f,
      Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    let ξ := (HomologicalComplex.extendXIso R.cocomplex ComplexShape.embeddingUpNat
      (i := i) rfl).hom
    have hn : (bcMap h).app (R.cochainComplex.X (ComplexShape.embeddingUpNat.f i)) ≫
        (smallEtalePushforward f').map ((smallEtalePullback g').map ξ) =
        (smallEtalePullback g).map ((smallEtalePushforward f).map ξ) ≫
        (bcMap h).app (R.cocomplex.X i) :=
      ((bcMap h).naturality _).symm
    rw [reassoc_of% hn]
    congr 1
    erw [Category.id_comp]
    change _ = ((bcMap h).app _ ≫ (smallEtalePushforward f').map (ψ.f i)) ≫ _
    rw [Category.assoc]
    congr 2
    erw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  · exact IsZero.eq_of_tgt (HomologicalComplex.isZero_extend_X
      (((smallEtalePushforward f').mapHomologicalComplex _).obj R'.cocomplex)
      ComplexShape.embeddingUpNat i' (fun j hj ↦ hi ⟨j, hj⟩)) _ _

end Int

end WeilConjectures.TraceFormula.Proj
end

end
