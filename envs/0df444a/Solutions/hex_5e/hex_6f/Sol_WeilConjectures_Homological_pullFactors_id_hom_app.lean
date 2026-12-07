-- Prove2me | solution 1 for WeilConjectures.Homological.pullFactors_id_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:49.012715+00:00
-- url     : https://prove2.me/submissions/4784e834-aca4-463f-b51c-1dd5037f6bcd

import Mathlib
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.pullFactors_id_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors pullQIso ι_map_pullQIso)
open WeilConjectures.TraceFormula.Proj (plusQIso)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

section Normalisation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "ppId" => WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso

/-- The factorization of the identity functor on $D^+$ -/
theorem _root_.solution (J : HomotopyCategory.Plus B) :
    (pullFactors (𝟭 B)).hom.app J = (ppId B).hom.app (DerivedCategory.Plus.Qh.obj J) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective J
  apply DerivedCategory.Plus.ι.map_injective
  let Q : CochainComplex B ℤ ⥤ DerivedCategory B := DerivedCategory.Q
  let W := HomologicalComplex.quasiIso B (.up ℤ)
  let a : (𝟭 B).mapDerivedCategory ≅ 𝟭 (DerivedCategory B) :=
    (Localization.fullyFaithfulWhiskeringLeft Q W (DerivedCategory B)).preimageIso
      ((𝟭 B).mapDerivedCategoryFactors ≪≫
        Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso B (.up ℤ)) Q ≪≫
        Functor.leftUnitor Q ≪≫ (Functor.rightUnitor Q).symm)
  have hι : ∀ M, DerivedCategory.Plus.ι.map ((ppId B).hom.app M) =
      a.hom.app (DerivedCategory.Plus.ι.obj M) := by
    intro M
    have := congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
      (X := pullPlus (𝟭 B)) (Y := 𝟭 _)
      (Functor.isoWhiskerLeft DerivedCategory.Plus.ι a ≪≫ Functor.rightUnitor _ ≪≫
        (Functor.leftUnitor _).symm).hom) M
    simp only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Category.comp_id] at this
    exact this.trans (Category.comp_id _)
  have hQ : ∀ P : CochainComplex B ℤ, a.hom.app (Q.obj P) = (𝟭 B).mapDerivedCategoryFactors.hom.app P := by
    intro P
    have := congr_app ((Localization.fullyFaithfulWhiskeringLeft Q W (DerivedCategory B)).map_preimage
      ((𝟭 B).mapDerivedCategoryFactors ≪≫
        Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso B (.up ℤ)) Q ≪≫
        Functor.leftUnitor Q ≪≫ (Functor.rightUnitor Q).symm).hom) P
    have hid : (Functor.mapHomologicalComplexIdIso B (.up ℤ)).hom.app P = 𝟙 _ := by
      ext n; simp; rfl
    simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id, hid,
      CategoryTheory.Functor.map_id] at this
    refine this.trans ?_
    erw [Category.id_comp, Category.comp_id]
  change DerivedCategory.Plus.ι.map (pullQIso (𝟭 B) L).hom = _
  rw [ι_map_pullQIso, hι]
  have n := a.hom.naturality (plusQIso L).hom
  have n' : a.hom.app (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L)) =
      (𝟭 B).mapDerivedCategory.map (plusQIso L).hom ≫ a.hom.app (DerivedCategory.Q.obj L.obj) ≫
        (plusQIso L).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact n.symm
  erw [n', hQ]
  rfl

section Composition

variable [EnoughInjectives A] [EnoughInjectives B]

end Composition

end Normalisation

end WeilConjectures.Homological

namespace WeilConjectures.Etale

variable {X Y : Scheme.{0}}

end WeilConjectures.Etale
end

end
