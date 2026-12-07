-- Prove2me | solution 1 for WeilConjectures.Etale.affine_line_coefficients_counit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:15.1705+00:00
-- url     : https://prove2.me/submissions/20abe6da-2b57-44e4-8747-495528f29289

import Mathlib
import Definitions.hex_68.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineCoefficients
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
import Definitions.hex_4c.hex_92.Def_WeilConjectures_PoincareDuality_TraceFKAffineCoefficientComponentCore
import Theorems.hex_a4.hex_2e.Thm_WeilConjectures_PoincareDuality_TraceFK_CoefficientComponent_counit_chain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affine_line_coefficients_counit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι isClosedImmersion_infι)
open WeilConjectures.TraceFormula.Additivity (shriekEqIso shriekIsoOfIso pullbackEquivOfIso pullbackCongr)
open WeilConjectures.PoincareDuality.TraceFK

open private smallEtalePullbackConstantAdjunction from Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
open private affineLineOpenIso affineLine_open_range from Definitions.hex_68.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineCoefficients

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true in

private theorem terminal_sections_identity (X : Scheme.{0}) :
    smallEtalePushforwardTerminalSectionsIso (𝟙 X) =
      Functor.isoWhiskerRight (smallEtalePushforwardId X)
          ((sheafSections (smallEtaleSiteTopology X) Ab.{1}).obj
            (Opposite.op (⊤_ SmallEtaleSite X))) ≪≫
        Functor.leftUnitor
          ((sheafSections (smallEtaleSiteTopology X) Ab.{1}).obj
            (Opposite.op (⊤_ SmallEtaleSite X))) := by
  ext
  dsimp [smallEtalePushforwardTerminalSectionsIso, smallEtalePushforwardId]
  simp only [Functor.sheafPushforwardContinuousId'_hom_app_hom_app]
  congr
  cat_disch

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem terminal_sections_composition
    {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.isoWhiskerLeft (smallEtalePushforward f)
          (smallEtalePushforwardTerminalSectionsIso g) ≪≫
        smallEtalePushforwardTerminalSectionsIso f =
      (Functor.associator (smallEtalePushforward f) (smallEtalePushforward g)
          ((sheafSections (smallEtaleSiteTopology Z) Ab.{1}).obj
            (Opposite.op (⊤_ SmallEtaleSite Z)))).symm ≪≫
        Functor.isoWhiskerRight (smallEtalePushforwardComp f g)
          ((sheafSections (smallEtaleSiteTopology Z) Ab.{1}).obj
            (Opposite.op (⊤_ SmallEtaleSite Z))) ≪≫
        smallEtalePushforwardTerminalSectionsIso (f ≫ g) := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  unfold smallEtalePushforward
  dsimp [smallEtalePushforwardTerminalSectionsIso, smallEtalePushforwardComp]
  simp only [Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    Category.id_comp, ← Functor.map_comp, ← op_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  simpa only [Quiver.Hom.unop_op] using
    ((terminalIsTerminal.isTerminalObj (smallEtaleBaseChange g)
      (⊤_ SmallEtaleSite Z)).isTerminalObj (smallEtaleBaseChange f) _).hom_ext _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem pullback_constants_as_adjunction
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    smallEtalePullbackConstantIso f =
      Adjunction.leftAdjointCompIso
        (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal)
        (smallEtalePullbackPushforwardAdjunction f)
        (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal)
        (smallEtalePushforwardTerminalSectionsIso f) := by
  let adjC : constantSheaf (smallEtaleSiteTopology Y) Ab.{1} ⋙
      smallEtalePullback f ⊣ _ :=
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).comp
      (smallEtalePullbackPushforwardAdjunction f)
  let adjT := adjC.ofNatIsoRight (smallEtalePushforwardTerminalSectionsIso f)
  let adjX := constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal
  have hC :
      (Adjunction.leftAdjointCompIso
        (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal)
        (smallEtalePullbackPushforwardAdjunction f)
        (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal)
        (smallEtalePushforwardTerminalSectionsIso f)).hom =
        (conjugateEquiv adjX adjC).symm
          (smallEtalePushforwardTerminalSectionsIso f).inv := by
    rfl
  apply Iso.ext
  apply NatTrans.ext
  funext A
  rw [hC]
  change (adjT.leftAdjointUniq adjX).hom.app A = _
  apply (adjT.homEquiv A _).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply]
  rw [Adjunction.homEquiv_unit]
  rw [← unit_conjugateEquiv_symm adjX adjC
    (smallEtalePushforwardTerminalSectionsIso f).inv A]
  simp [adjX]

private theorem pullback_constants_identity (X : Scheme.{0}) :
    smallEtalePullbackConstantIso (𝟙 X) =
      Functor.isoWhiskerLeft (constantSheaf (smallEtaleSiteTopology X) Ab.{1})
          (smallEtalePullbackId X) ≪≫
        Functor.rightUnitor (constantSheaf (smallEtaleSiteTopology X) Ab.{1}) := by
  rw [pullback_constants_as_adjunction]
  exact Adjunction.leftAdjointCompIso_comp_id _ _ _ _
    (terminal_sections_identity X)

private theorem pullback_constants_composition {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.isoWhiskerLeft (constantSheaf (smallEtaleSiteTopology Z) Ab.{1})
          (smallEtalePullbackComp f g).symm ≪≫
        smallEtalePullbackConstantIso (f ≫ g) =
      (Functor.associator (constantSheaf (smallEtaleSiteTopology Z) Ab.{1})
          (smallEtalePullback g) (smallEtalePullback f)).symm ≪≫
        Functor.isoWhiskerRight (smallEtalePullbackConstantIso g) (smallEtalePullback f) ≪≫
        smallEtalePullbackConstantIso f := by
  simp only [pullback_constants_as_adjunction]
  exact Adjunction.leftAdjointCompIso_assoc _ _ _ _ _ _ _ _ _ _
    (terminal_sections_composition f g)

private theorem beta_const_unit {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (A : Ab.{1}) :
    (constAdj Y).homEquiv A _ (betaConst g A) ≫
        (smallEtalePushforwardTerminalSectionsIso g).hom.app (const Y' A) =
      (constAdj Y').unit.app A := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (smallEtalePullbackConstantAdjunction g)
    (constAdj Y') A
  change (smallEtalePullbackConstantAdjunction g).homEquiv _ _ (constIso g A).hom = _ at h
  rw [← h]
  unfold smallEtalePullbackConstantAdjunction
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  rfl

private lemma terminal_sections_apply {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (F : SmallEtaleAbelianSheaf Y') (x) :
    ((smallEtalePushforwardTerminalSectionsIso g).hom.app F) x =
      F.obj.map (PreservesTerminal.iso (smallEtaleBaseChange g)).inv.op x :=
  rfl

private lemma constant_adjunction_apply {X : Scheme.{0}} (A : Ab.{1}) (F : SmallEtaleAbelianSheaf X)
    (f : const X A ⟶ F) (k : A) :
    (constAdj X).homEquiv A F f k = f.hom.app (op (⊤_ _))
      ((toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj A)).app (op (⊤_ _)) k) := by
  rw [Adjunction.homEquiv_unit]
  rfl

private lemma constant_sections_map (A : Ab.{1}) {X : Scheme.{0}}
    {T T' : SmallEtaleSite X} (w : T' ⟶ T) (a : A) :
    (const X A).obj.map w.op (cst A T a) = cst A T' a := by
  have h := (toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj A)).naturality w.op
  simp only [Functor.const_obj_map] at h
  exact (ConcreteCategory.congr_hom h a).symm

private theorem beta_constant_top {W V : Scheme.{0}} (b : W ⟶ V) (A : Ab.{1}) (x : A) :
    (betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let e := PreservesTerminal.iso (smallEtaleBaseChange b)
  let G := const W A
  have h := ConcreteCategory.congr_hom (beta_const_unit b A) x
  rw [ConcreteCategory.comp_apply, constant_adjunction_apply, terminal_sections_apply,
    ← Adjunction.homEquiv_id, constant_adjunction_apply] at h
  have hh : G.obj.map e.inv.op
      ((betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x)) =
      cst A (⊤_ SmallEtaleSite W) x := by
    exact h
  apply (ConcreteCategory.bijective_of_isIso (G.obj.map e.inv.op)).1
  exact hh.trans (constant_sections_map A e.inv x).symm

private theorem beta_constant_restriction_unit {W V : Scheme.{0}} (b : W ⟶ V) [hb : Etale b] (A : Ab.{1}) :
    betaConst b A =
      (restrAdj b).unit.app (const V A) ≫ (smallEtalePushforward b).map (restrConstIso b A).hom := by
  change (smallEtalePullbackPushforwardAdjunction b).homEquiv _ _ (constIso b A).hom = _
  rw [Adjunction.homEquiv_unit]
  have h := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj b)
    (smallEtalePullbackPushforwardAdjunction b) (const V A)
  rw [← h]
  simp only [restrConstIso, Iso.trans_hom, Functor.map_comp, Category.assoc, restrIsoPullback]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem restriction_constant_basechange_top {W V : Scheme.{0}} (b : W ⟶ V) [hb : Etale b] (A : Ab.{1}) (x : A) :
    (restrConstIso b A).hom.hom.app (op ((smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)))
      (cst A ((etaleMap b).obj ((smallEtaleBaseChange b).obj (⊤_ _))) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let T := (⊤_ SmallEtaleSite V)
  let ψ := (restrConstIso b A).hom
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A T x)) (beta_constant_restriction_unit b A)
  change _ = ψ.hom.app (op ((smallEtaleBaseChange b).obj T))
    ((const V A).obj.map ((etaleMapAdj b).counit.app T).op (cst A T x)) at h
  exact (congrArg (ψ.hom.app (op ((smallEtaleBaseChange b).obj T)))
    (constant_sections_map A ((etaleMapAdj b).counit.app T) x)).symm.trans
      (h.symm.trans (beta_constant_top b A x))

set_option backward.isDefEq.respectTransparency.types false in

private theorem restriction_constant_value {W V : Scheme.{0}} (b : W ⟶ V) [hb : Etale b] (A : Ab.{1}) (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).hom.hom.app (op T) (cst A ((etaleMap b).obj T) x) = cst A T x := by
  let T₀ := (smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)
  let ρ := (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange b) (⊤_ SmallEtaleSite V)).from T
  let ψ := (restrConstIso b A).hom
  have h := NatTrans.naturality_apply ψ.hom ρ.op (cst A ((etaleMap b).obj T₀) x)
  change ψ.hom.app (op T)
      ((const V A).obj.map ((etaleMap b).map ρ).op (cst A ((etaleMap b).obj T₀) x)) =
    (const W A).obj.map ρ.op (ψ.hom.app (op T₀) (cst A ((etaleMap b).obj T₀) x)) at h
  rw [constant_sections_map, restriction_constant_basechange_top b A x, constant_sections_map] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in

private theorem restriction_constant_inverse_value {W V : Scheme.{0}} (b : W ⟶ V) [hb : Etale b] (A : Ab.{1}) (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).inv.hom.app (op T) (cst A T x) =
      cst A ((etaleMap b).obj T) x := by
  let e := restrConstIso b A
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A ((etaleMap b).obj T) x)) e.hom_inv_id
  change e.inv.hom.app (op T) (e.hom.hom.app (op T) (cst A ((etaleMap b).obj T) x)) =
    cst A ((etaleMap b).obj T) x at h
  rw [restriction_constant_value b A] at h
  exact h

private theorem equivalence_counit_projection
    {C D : Type*} [hC : Category C] [hD : Category D]
    (F : C ⥤ D) (G : D ⥤ C) (eta : 𝟭 C ≅ F ⋙ G) (epsilon : G ⋙ F ≅ 𝟭 D)
    (Y : D) :
    (CategoryTheory.Equivalence.mk F G eta epsilon).toAdjunction.counit.app Y =
      epsilon.hom.app Y := by
  rfl

private theorem pullback_congr_constants {A B : Scheme.{0}} {f g : A ⟶ B}
    (h : f = g) (M : Ab.{1}) :
    (pullbackCongr h).hom.app (const B M) ≫ (constIso g M).hom =
      (constIso f M).hom := by
  subst h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

private theorem pullback_constants_component_composition {X Y Z : Scheme.{0}}
    (g : Y ⟶ X) (h : Z ⟶ Y) (A : Ab.{1}) :
    (smallEtalePullbackComp h g).inv.app (const X A) ≫ (constIso (h ≫ g) A).hom =
      (smallEtalePullback h).map (constIso g A).hom ≫ (constIso h A).hom := by
  have hc := congrArg (fun e => e.hom.app A) (pullback_constants_composition h g)
  simpa [constIso] using hc

private theorem pullback_equivalence_counit {U V : Scheme.{0}} (e : U ≅ V)
    (F : SmallEtaleAbelianSheaf V) :
    (pullbackEquivOfIso e).toAdjunction.counit.app F =
      ((smallEtalePullbackComp e.inv e.hom).symm ≪≫
        pullbackCongr e.inv_hom_id ≪≫ smallEtalePullbackId V).hom.app F := by
  exact equivalence_counit_projection
    (smallEtalePullback e.inv) (smallEtalePullback e.hom)
    ((smallEtalePullbackId U).symm ≪≫ pullbackCongr e.hom_inv_id.symm ≪≫
      smallEtalePullbackComp e.hom e.inv)
    ((smallEtalePullbackComp e.inv e.hom).symm ≪≫
      pullbackCongr e.inv_hom_id ≪≫ smallEtalePullbackId V) F

private theorem shriek_comp_mate {W V U : Scheme.{0}}
    (b : W ⟶ V) [hb : Etale b] (a : V ⟶ U) [ha : Etale a]
    {B : SmallEtaleAbelianSheaf W} {F : SmallEtaleAbelianSheaf U}
    (m : (shriek a).obj ((shriek b).obj B) ⟶ F) :
    (shriekAdj (b ≫ a)).homEquiv _ _ ((shriekCompIso b a).hom.app B ≫ m) =
      (shriekAdj b).homEquiv _ _ ((shriekAdj a).homEquiv _ _ m) ≫
        (restrCompIso b a).inv.app F := by
  let H := shriekAdj (b ≫ a)
  let J := (shriekAdj b).comp (shriekAdj a)
  let R := restrCompIso b a
  let J' := J.ofNatIsoRight R.symm
  change H.homEquiv _ _ ((H.leftAdjointUniq J').hom.app B ≫ m) = _
  calc
    _ = H.homEquiv _ _ ((H.leftAdjointUniq J').hom.app B) ≫ (restr (b ≫ a)).map m :=
      H.homEquiv_naturality_right _ _
    _ = J'.homEquiv _ _ m := by
      rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    _ = _ := by
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
      rfl

private theorem etale_aug_mate {W V : Scheme.{0}} (b : W ⟶ V) [hb : Etale b]
    (M : Ab.{1}) :
    (shriekAdj b).homEquiv _ _ (etaleAug b M) = (restrConstIso b M).inv := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).2
  rw [Adjunction.homEquiv_counit]
  rfl

private abbrev constant_terminal_adjoint (X : Scheme.{0}) :=
  constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)

private theorem restr_const_comp_inv {W V X : Scheme.{0}}
    (b : W ⟶ V) [hb : Etale b] (a : V ⟶ X) [ha : Etale a] (M : Ab.{1}) :
    (restrConstIso b M).inv ≫ (restr b).map (restrConstIso a M).inv ≫
        (restrCompIso b a).inv.app (const X M) = (restrConstIso (b ≫ a) M).inv := by
  have hcomp (T : SmallEtaleSite W) (x : M) :
      ((restrCompIso b a).inv.app (const X M)).hom.app (op T)
          (cst M ((etaleMap a).obj ((etaleMap b).obj T)) x) =
        cst M ((etaleMap (b ≫ a)).obj T) x := by
    change (const X M).obj.map ((etaleMapCompIso b a).hom.app T).op
      (cst M ((etaleMap a).obj ((etaleMap b).obj T)) x) = _
    exact constant_sections_map M _ x
  apply ((constant_terminal_adjoint W).homEquiv M _).injective
  ext x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change ((restrCompIso b a).inv.app (const X M)).hom.app (op (termObj W))
      ((restrConstIso a M).inv.hom.app (op ((etaleMap b).obj (termObj W)))
        ((restrConstIso b M).inv.hom.app (op (termObj W)) (cst M (termObj W) x))) =
    (restrConstIso (b ≫ a) M).inv.hom.app (op (termObj W)) (cst M (termObj W) x)
  rw [restriction_constant_inverse_value, restriction_constant_inverse_value, hcomp, restriction_constant_inverse_value]

private theorem etale_aug_comp {W V X : Scheme.{0}}
    (b : W ⟶ V) [hb : Etale b] (a : V ⟶ X) [ha : Etale a] (M : Ab.{1}) :
    genTransition a b M ≫ etaleAug a M = etaleAug (b ≫ a) M := by
  apply ((shriekAdj (b ≫ a)).homEquiv _ _).injective
  have hmate {F : SmallEtaleAbelianSheaf X}
      (t : (shriek a).obj (const V M) ⟶ F) :
      (shriekAdj (b ≫ a)).homEquiv _ _ (genTransition a b M ≫ t) =
        (restrConstIso b M).inv ≫ (restr b).map ((shriekAdj a).homEquiv _ _ t) ≫
          (restrCompIso b a).inv.app F := by
    unfold genTransition
    rw [Category.assoc, shriek_comp_mate, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right, etale_aug_mate, Category.assoc]
  rw [hmate, etale_aug_mate, etale_aug_mate]
  exact restr_const_comp_inv b a M

private theorem left_adj_counit_factor {C D : Type*} [hC : Category C] [hD : Category D]
    {F L : C ⥤ D} {R S : D ⥤ C}
    (a : F ⊣ R) (b : L ⊣ S) (r : R ≅ S)
    {X : C} {Y : D} (v : X ⟶ R.obj Y) (m : L.obj X ⟶ Y)
    (hm : m = L.map (v ≫ r.hom.app Y) ≫ b.counit.app Y) :
    (a.leftAdjointUniq (b.ofNatIsoRight r.symm)).hom.app X ≫ m =
      F.map v ≫ a.counit.app Y := by
  let b' := b.ofNatIsoRight r.symm
  let c := a.leftAdjointUniq b'
  have hb : b'.counit.app Y = L.map (r.hom.app Y) ≫ b.counit.app Y := by
    calc
      _ = (b'.homEquiv _ Y).symm (𝟙 _) := (b'.homEquiv_symm_id Y).symm
      _ = _ := by
        rw [Adjunction.homEquiv_ofNatIsoRight_symm_apply, Category.id_comp,
          Adjunction.homEquiv_counit]
        rfl
  have hm' : m = L.map v ≫ b'.counit.app Y := by
    rw [hb, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    exact hm
  calc
    c.hom.app X ≫ m = c.hom.app X ≫ L.map v ≫ b'.counit.app Y := by rw [hm']
    _ = F.map v ≫ c.hom.app (R.obj Y) ≫ b'.counit.app Y := by
      rw [← c.hom.naturality_assoc v]
    _ = F.map v ≫ a.counit.app Y := by rw [Adjunction.leftAdjointUniq_hom_app_counit]

private theorem pullback_equiv_const_counit {U V : Scheme.{0}} (e : U ≅ V)
    (M : Ab.{1}) :
    (pullbackEquivOfIso e).toAdjunction.counit.app (const V M) =
      (smallEtalePullback e.inv).map (constIso e.hom M).hom ≫ (constIso e.inv M).hom := by
  have hid : (constIso (𝟙 V) M).hom =
      (smallEtalePullbackId V).hom.app (const V M) := by
    rw [constIso, pullback_constants_identity]
    rfl
  rw [pullback_equivalence_counit]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [← hid, pullback_congr_constants]
  exact pullback_constants_component_composition e.hom e.inv M

private theorem shriek_iso_const_aug {U V : Scheme.{0}} (e : U ≅ V) (M : Ab.{1}) :
    (shriekIsoOfIso e).hom.app ((Const U).obj M) ≫ (constIso e.inv M).hom =
      etaleAug e.hom M := by
  let r := restrIsoPullback e.hom
  let q := (pullbackEquivOfIso e).toAdjunction
  let v := (restrConstIso e.hom M).inv
  have hm : (constIso e.inv M).hom =
      (smallEtalePullback e.inv).map (v ≫ r.hom.app (const V M)) ≫
        q.counit.app (const V M) := by
    change (constIso e.inv M).hom =
      (smallEtalePullback e.inv).map
        (((constIso e.hom M).inv ≫ r.inv.app (const V M)) ≫ r.hom.app (const V M)) ≫
        q.counit.app (const V M)
    rw [Category.assoc, r.inv_hom_id_app, Category.comp_id,
      pullback_equiv_const_counit,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  exact left_adj_counit_factor (X := (Const U).obj M) (shriekAdj e.hom) q r v
    (constIso e.inv M).hom hm

private theorem shriek_eq_const_aug {U X : Scheme.{0}} {a b : U ⟶ X}
    [ha : Etale a] [hb : Etale b] (h : a = b) (M : Ab.{1}) :
    (shriekEqIso h).hom.app (const U M) ≫ etaleAug b M = etaleAug a M := by
  subst h
  simp only [shriekEqIso, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

private def coefficients_abstract {U W X : Scheme.{0}} (e : U ≅ W) (j : W ⟶ X) [Etale j]
    (ι : U ⟶ X) [Etale ι] (he : e.hom ≫ j = ι) :
    Const U ⋙ shriek ι ≅ (Const X ⋙ restr j) ⋙ shriek j := by
  let a := Functor.isoWhiskerLeft (Const U) (shriekIsoOfIso e) ≪≫
    smallEtalePullbackConstantIso e.inv
  let b := Functor.isoWhiskerLeft (Const X) (restrIsoPullback j) ≪≫
    smallEtalePullbackConstantIso j
  exact Functor.isoWhiskerLeft _ (shriekEqIso he.symm ≪≫ shriekCompIso e.hom j) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (a ≪≫ b.symm) _

private theorem coefficients_abstract_component {U W X : Scheme.{0}} (e : U ≅ W)
    (j : W ⟶ X) [Etale j] (ι : U ⟶ X) [Etale ι] (he : e.hom ≫ j = ι) (M : Ab.{1}) :
    (coefficients_abstract e j ι he).hom.app M =
      (shriekEqIso he.symm).hom.app (const U M) ≫
        (shriekCompIso e.hom j).hom.app (const U M) ≫
          (shriek j).map ((shriekIsoOfIso e).hom.app ((Const U).obj M) ≫
            (constIso e.inv M).hom ≫ (restrConstIso j M).inv) :=
  CoefficientComponent.hom_app (Const U) (Const W) (Const X)
    (shriek ι) (shriek (e.hom ≫ j)) (shriek e.hom) (smallEtalePullback e.inv)
    (shriek j) (restr j) (smallEtalePullback j)
    (shriekEqIso he.symm) (shriekCompIso e.hom j)
    (shriekIsoOfIso e) (smallEtalePullbackConstantIso e.inv)
    (restrIsoPullback j) (smallEtalePullbackConstantIso j) M

private theorem coefficients_abstract_counit {U W X : Scheme.{0}} (e : U ≅ W)
    (j : W ⟶ X) [Etale j] (ι : U ⟶ X) [Etale ι] (he : e.hom ≫ j = ι) (M : Ab.{1}) :
    (coefficients_abstract e j ι he).hom.app M ≫ (shriekAdj j).counit.app (const X M) =
      etaleAug ι M :=
  CoefficientComponent.counit_chain (shriek j)
    ((shriekEqIso he.symm).hom.app (const U M))
    ((shriekCompIso e.hom j).hom.app (const U M))
    ((shriekIsoOfIso e).hom.app ((Const U).obj M))
    (constIso e.inv M).hom (restrConstIso j M).inv
    ((shriekAdj j).counit.app (const X M))
    (etaleAug e.hom M) (etaleAug (e.hom ≫ j) M)
    ((coefficients_abstract e j ι he).hom.app M) (etaleAug ι M)
    (coefficients_abstract_component e j ι he M)
    (shriek_iso_const_aug e M)
    (etale_aug_comp e.hom j M)
    (shriek_eq_const_aug he.symm M)

/-- The counit of the affine line read on the complement of infinity -/
theorem _root_.solution
    (A : Type) [hA : CommRing A] (M : Ab.{1}) :
    letI closedInfinity : IsClosedImmersion (infι A) := isClosedImmersion_infι A
    (affineLine_coefficients A).hom.app M ≫
      (shriekAdj (jCompl (infι A))).counit.app (const (P1 A) M) =
    etaleAug (P1.ιU A) M := by
  letI closedInfinity : IsClosedImmersion (infι A) := isClosedImmersion_infι A
  exact coefficients_abstract_counit (affineLineOpenIso A) (jCompl (infι A)) (P1.ιU A)
    (IsOpenImmersion.isoOfRangeEq_hom_fac (P1.ιU A) (jCompl (infι A))
      (affineLine_open_range A)) M

end WeilConjectures.Etale
end

end
