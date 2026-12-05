-- Prove2me | solution 1 for WeilConjectures.P1Proper.TorsorClass.exists_real_of_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:23.684822+00:00
-- url     : https://prove2.me/submissions/ed6a6d10-950a-4d25-9bf4-70373b8a12f1

import Mathlib
import Definitions.hex_2f.hex_b8.Def_WeilConjectures_P1Proper_TorsorClassRestr
import Theorems.hex_b9.hex_da.Thm_WeilConjectures_P1Proper_TorsorClass_exists_real_affine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.TorsorClass.exists_real_of_isAffine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}} {Z : Scheme.{u}} (j : Z ⟶ X) [AlgebraicGeometry.Etale j]

variable [Finite M]

/-- Every section is realized over an affine object of the étale site -/
theorem _root_.solution (U : X.Etale) [IsAffine U.left]
    {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact) [Injective S.X₂]
    (e : S.X₁ ≅ LCM X M) (s : ToType (S.X₃.obj.obj (op U))) :
    ∃ P : FEtTorsor U.left M, Nonempty (Real S e s P) := by
  let jU := U.hom
  let Sz := S.map (restr jU)
  have hSz : Sz.ShortExact := hS.map_of_exact (restr jU)
  have : Injective Sz.X₂ := Injective.injective_of_adjoint (shriekShAdj jU) S.X₂
  let ez : Sz.X₁ ≅ LCM U.left M := (restr jU).mapIso e ≪≫ restrLC jU
  let sz : ToType (Sz.X₃.obj.obj (op (topEtale U.left))) := S.X₃.obj.map (topToU U).op s
  obtain ⟨P, ⟨Rz⟩⟩ := exists_real_affine (M := M) U.left.isoSpec hSz ez sz
  refine ⟨P, ⟨?_⟩⟩
  let lam : Eobj U P ⟶ (etaleMap jU).obj (Eobj (topEtale U.left) P) :=
    MorphismProperty.Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ (P.p ≫ 𝟙 _) ≫ U.hom = P.p ≫ U.hom
      simp) trivial
  exact
    { y := S.X₂.obj.map lam.op Rz.y
      g_y := by
        rw [NatTrans.naturality_apply]
        have h1 := Rz.g_y
        change S.g.hom.app (op ((etaleMap jU).obj (Eobj (topEtale U.left) P))) Rz.y =
          S.X₃.obj.map ((etaleMap jU).map (projE (topEtale U.left) P)).op
          (S.X₃.obj.map (topToU U).op s) at h1
        rw [h1, map_map_apply, map_map_apply]
        congr 1
      act_y := fun m ↦ by
        have hk : actE U P m ≫ lam = lam ≫ (etaleMap jU).map (actE (topEtale U.left) P m) :=
          MorphismProperty.Over.Hom.ext (by
            change P.act m ≫ 𝟙 _ = 𝟙 _ ≫ P.act m
            simp)
        rw [map_map_apply, hk, ← map_map_apply]
        have h2 := Rz.act_y m
        change S.X₂.obj.map ((etaleMap jU).map (actE (topEtale U.left) P m)).op Rz.y =
          (show ToType (S.X₂.obj.obj (op ((etaleMap jU).obj (Eobj (topEtale U.left) P)))) from
            Rz.y) + S.f.hom.app _ (e.inv.hom.app _
              (cst ((etaleMap jU).obj (Eobj (topEtale U.left) P)) m)) at h2
        rw [h2, map_add, fcst_map] }

end WeilConjectures.P1Proper.TorsorClass
end

end
