-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.oneStep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:57.294341+00:00
-- url     : https://prove2.me/submissions/def8de1d-d009-4361-9645-d99c920ec2b9

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_48.hex_95.Def_WeilConjectures_PoincareDuality_RelDualityFib
import Theorems.hex_9a.hex_40.Thm_WeilConjectures_PoincareDuality_FundSucc_higher_shriekGenMap_factor_of_loc
import Theorems.hex_45.hex_a1.Thm_WeilConjectures_PoincareDuality_FundSucc_shriekLocProp_elemFib
import Theorems.hex_5a.hex_d5.Thm_WeilConjectures_PoincareDuality_FundSucc_shriek_shriekGenMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.oneStep`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section GenNat

variable {U V : Scheme.{0}} (g : V ⟶ U) [AlgebraicGeometry.Etale g] (N : ℕ)

lemma restrCompIso_inv_app_apply {W : Scheme.{0}} (a : W ⟶ V) [AlgebraicGeometry.Etale a]
    (F : SmallEtaleAbelianSheaf U) (T : W.Etale)
    (x : ToType (F.obj.obj (op ((etaleMap g).obj ((etaleMap a).obj T))))) :
    ((restrCompIso a g).inv.app F).hom.app (op T) x =
      F.obj.map ((etaleMapCompIso a g).hom.app T).op x := rfl

lemma genShriekIso_eSec (A : V.Etale) :
    (genShriekIso g N A).hom.hom.app (op ((etaleMap g).obj A)) (eSec ((etaleMap g).obj A) N) =
      ((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N) := by
  have hU : (shriekAdj (A.hom ≫ g)).unit.app (const A.left (zmodAb N)) ≫
      (restr (A.hom ≫ g)).map (genShriekIso g N A).hom =
      (((shriekAdj A.hom).comp (shriekAdj g)).ofNatIsoRight (restrCompIso A.hom g).symm).unit.app
        (const A.left (zmodAb N)) :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  rw [TraceFormula.Glue.unit_ofNatIsoRight_app, Adjunction.comp_unit_app] at hU
  have h1 := congrArg (fun φ ↦ φ.hom.app (op (termObj A.left))
    ((cAdj A).unit.app (zmodAb N) (ULift.up 1))) hU
  change (genShriekIso g N A).hom.hom.app
      (op ((etaleMap ((etaleMap g).obj A).hom).obj (termObj ((etaleMap g).obj A).left)))
      (eSec' ((etaleMap g).obj A) N) =
    ((restrCompIso A.hom g).inv.app ((shriek g).obj (genSheaf A N))).hom.app (op (termObj A.left))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app
        (op ((etaleMap A.hom).obj (termObj A.left))) (eSec' A N)) at h1
  rw [restrCompIso_inv_app_apply] at h1
  have hmor : ((etaleMapCompIso A.hom g).hom.app (termObj A.left)).op ≫
      (isoTop ((etaleMap g).obj A)).inv.op = ((etaleMap g).map (isoTop A).inv).op := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    simp [isoTop, etaleMapCompIso]
    rfl
  rw [eSec, eSec, NatTrans.naturality_apply, h1]
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf A N)).hom]
  change _ = ((shriek g).obj (genSheaf A N)).obj.map ((etaleMap g).map (isoTop A).inv).op
    (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op ((etaleMap A.hom).obj (termObj A.left)))
      (eSec' A N))
  rw [← hmor, Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

lemma genHomOf_etaleMap {A B : V.Etale} (m : A ⟶ B) :
    genHomOf N ((etaleMap g).map m) ≫ (genShriekIso g N B).hom =
      (genShriekIso g N A).hom ≫ (shriek g).map (genHomOf N m) := by
  apply hom_ext_eSec
  change (genShriekIso g N B).hom.hom.app _ ((genHomOf N ((etaleMap g).map m)).hom.app _
      (eSec _ N)) = ((shriek g).map (genHomOf N m)).hom.app _
      ((genShriekIso g N A).hom.hom.app _ (eSec _ N))
  rw [genHomOf_app_eSec, NatTrans.naturality_apply, genShriekIso_eSec, genShriekIso_eSec]
  have hu := congrArg (fun φ ↦ φ.hom.app (op A) (eSec A N))
    ((shriekAdj g).unit_naturality (genHomOf N m))
  change ((shriek g).map (genHomOf N m)).hom.app (op ((etaleMap g).obj A))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N)) =
    ((shriekAdj g).unit.app (genSheaf B N)).hom.app (op A)
      ((genHomOf N m).hom.app (op A) (eSec A N)) at hu
  rw [genHomOf_app_eSec] at hu
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf B N)).hom] at hu
  exact hu.symm

end GenNat

section Decomp

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma shriekGenObjHom_eq {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] :
    shriekGenObjHom g h = (etaleMap g).map (overObjHom h) ≫ (termIso g).hom := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id h).symm

theorem exists_shriekGenMap_eq {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] (ν : ℕ) :
    ∃ (α : shriekGen ℓ (h ≫ g) ν ≅ (shriek g).obj (genSheaf (overObj h) (ℓ ^ (ν + 1))))
      (β : (shriek g).obj (genSheaf (termObj V₁) (ℓ ^ (ν + 1))) ≅ shriekGen ℓ g ν),
      shriekGenMap ℓ g h ν =
        α.hom ≫ (shriek g).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h)) ≫ β.hom := by
  refine ⟨shriekGenIso ℓ (h ≫ g) ν ≪≫ genShriekIso g _ (overObj h),
    (genShriekIso g _ (termObj V₁)).symm ≪≫ genHomOfIso _ (termIso g) ≪≫
      (shriekGenIso ℓ g ν).symm, ?_⟩
  have key := genHomOf_etaleMap g (ℓ ^ (ν + 1)) (overObjHom h)
  rw [shriekGenMap_eq, shriekGenObjHom_eq, ← genHomOf_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, genHomOfIso]
  rw [← reassoc_of% key, Iso.hom_inv_id_assoc]

end Decomp

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Loc

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S)

variable [Etale τ] [QuasiCompact fbar] [QuasiSeparated fbar]

end Loc

section LocUse

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

theorem higher_shriek_map_eq_zero (hL : ShriekLocProp fbar) (q : ℕ)
    {G₁ G₂ : SmallEtaleAbelianSheaf (locW j fbar τ)} (Y : G₁ ⟶ G₂)
    (hG₁ : HenselPair.IsTorsionSheaf G₁)
    (hY : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map Y = 0) :
    (RfShriek.higher j fbar q).map ((shriek (locπ j fbar τ)).map Y) = 0 := by
  obtain ⟨c, hc⟩ := hL τ j q
  have := hc G₁ hG₁
  have h := c.naturality Y
  change (shriek τ).map ((RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map Y) ≫ c.app G₂ =
    c.app G₁ ≫ (RfShriek.higher j fbar q).map ((shriek (locπ j fbar τ)).map Y) at h
  rw [hY, Functor.map_zero, Limits.zero_comp] at h
  rw [← cancel_epi (c.app G₁), ← h, Limits.comp_zero]

end LocUse

section Tors

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma pos_pow_ell (ν : ℕ) : 0 < ℓ ^ (ν + 1) := pow_pos (Fact.out : ℓ.Prime).pos _

lemma isTorsionSheaf_shriek_genSheaf {X Y : Scheme.{0}} (a : Y ⟶ X) [Etale a] (V : Y.Etale)
    (ν : ℕ) : HenselPair.IsTorsionSheaf ((shriek a).obj (TorsionColim.genSheaf V (ℓ ^ (ν + 1)))) :=
  LambdaInj.isTorsionSheaf_of_nsmul_id (pos_pow_ell ℓ ν)
    (TorsionKilling.nsmul_id_map (shriek a) TorsionColim.nsmul_id_genSheaf)

end Tors

section Gen

variable (ℓ : ℕ) [Fact ℓ.Prime] {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j]
  (fbar : P ⟶ S) {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

theorem higher_shriekGenMap_comp_eq_zero (hL : ShriekLocProp fbar) {W₀' U₂ : Scheme.{0}} (a : W₀' ⟶ locW j fbar τ)
    [Etale a] (j₂ : U₂ ⟶ W₀') [Etale j₂] (ν q : ℕ)
    (H : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map (shriekGenMap ℓ a j₂ ν) = 0) :
    (RfShriek.higher j fbar q).map (shriekGenMap ℓ (a ≫ locπ j fbar τ) j₂ ν) = 0 := by
  obtain ⟨α, β, hm⟩ := exists_shriekGenMap_eq ℓ (a ≫ locπ j fbar τ) j₂ ν
  obtain ⟨α', β', hm'⟩ := exists_shriekGenMap_eq ℓ a j₂ ν
  set c := genHomOf (ℓ ^ (ν + 1)) (overObjHom j₂)
  have hc : (shriek a).map c = α'.inv ≫ shriekGenMap ℓ a j₂ ν ≫ β'.inv := by
    rw [hm']; simp
  have hT : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map ((shriek a).map c) = 0 := by
    rw [hc, Functor.map_comp, Functor.map_comp, H, Limits.zero_comp, Limits.comp_zero]
  have hsplit : (shriek (a ≫ locπ j fbar τ)).map c =
      (shriekCompIso a (locπ j fbar τ)).hom.app _ ≫
        (shriek (locπ j fbar τ)).map ((shriek a).map c) ≫
          (shriekCompIso a (locπ j fbar τ)).inv.app _ :=
    (NatIso.naturality_2 (shriekCompIso a (locπ j fbar τ)) c).symm
  rw [hm, hsplit, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    higher_shriek_map_eq_zero j fbar τ hL q _ (isTorsionSheaf_shriek_genSheaf ℓ a _ ν) hT]
  simp

set_option maxHeartbeats 400000 in

theorem higher_shriekGenMap_eq_zero_of_loc (hL : ShriekLocProp fbar) {W₀ U₂ W₁ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀]
    (j₂ : U₂ ⟶ pullback j₀ (locπ j fbar τ)) [Etale j₂] (t : W₁ ⟶ U₂) [Etale t] (ν q : ℕ)
    (H : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
      (shriekGenMap ℓ (pullback.snd j₀ (locπ j fbar τ)) j₂ ν) = 0) :
    (RfShriek.higher j fbar q).map
      (shriekGenMap ℓ j₀ (t ≫ j₂ ≫ pullback.fst j₀ (locπ j fbar τ)) ν) = 0 := by
  set b := pullback.fst j₀ (locπ j fbar τ)
  set a := pullback.snd j₀ (locπ j fbar τ)
  have key : ∀ (a' : pullback j₀ (locπ j fbar τ) ⟶ W) [Etale a'], a' = a ≫ locπ j fbar τ →
      (RfShriek.higher j fbar q).map (shriekGenMap ℓ a' j₂ ν) = 0 := by
    intro a' _ ha'
    subst ha'
    exact higher_shriekGenMap_comp_eq_zero ℓ j fbar τ hL a j₂ ν q H
  have h₁ := key (b ≫ j₀) pullback.condition
  rw [shriekGenMap_comp_eq ℓ j₀ (j₂ ≫ b) t ν, shriekGenMap_comp_eq ℓ j₀ b j₂ ν]
  simp only [Functor.map_comp, h₁, Limits.zero_comp, Limits.comp_zero]

end Gen

section Factor

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end Factor

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem hcMap_comp {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H) (r : ℕ) :
    hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  change x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

theorem hcMap_zero {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (r : ℕ) :
    hcMap i (0 : F ⟶ G) r = 0 := by
  ext x
  simp [hcMap, Ext.mk₀_zero]

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

theorem shriekLocProp_locF_elemFib (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B) {B' : Type} [CommRing B']
    (φ : B →+* B') (hφ : φ.Etale)
    (hred : ∀ ⦃T : Scheme.{0}⦄ (τ : T ⟶ Spec (.of B')) [Etale τ], IsReduced T) :
    ShriekLocProp (locF D.f (Spec.map (CommRingCat.ofHom φ))) := by
  letI : Algebra B B' := φ.toAlgebra
  have : Algebra.Etale B B' := hφ
  letI : Algebra K B' := ((algebraMap B B').comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B B' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType K B' := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact shriekLocProp_elemFib K (D.bc B') hred

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.Fib WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Rel

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e]

end Rel

theorem isClosed_singleton_of_locallyQuasiFinite {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] (x : X) (hy : IsClosed ({f x} : Set Y)) : IsClosed ({x} : Set X) := by
  have hF : IsClosed (f ⁻¹' {f x}) := hy.preimage f.continuous
  have := (f.isDiscrete_preimage_singleton (f x)).to_subtype
  have hc : IsClosed ({⟨x, rfl⟩} : Set (f ⁻¹' {f x})) := isClosed_discrete _
  have := hF.isClosedMap_subtype_val _ hc
  simpa using this

section E6

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] {B' : Type} [CommRing B']
  (φ : B →+* B')

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem rel_map_eq_zero (hL : ShriekLocProp D.f) {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ bcW₀ D e j₀ φ)
    [Etale j₂]
    {W'' : Scheme.{0}} (h'' : W'' ⟶ Spec (.of B')) [Etale h''] [Etale (bcJ₁ D e j₀ φ j₂ h'')]
    (ν q : ℕ) (H : (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j₂ ν) = 0) :
    (RfShriek.higher e D.f q).map (shriekGenMap ℓ j₀ (bcJ₁ D e j₀ φ j₂ h'') ν) = 0 := by
  exact higher_shriekGenMap_eq_zero_of_loc ℓ e D.f (Spec.map (CommRingCat.ofHom φ)) hL j₀ j₂
    (pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'') ν q H

theorem rel_map_factor_two (hL : ShriekLocProp D.f)
    (hL' : ShriekLocProp (locF D.f (Spec.map (CommRingCat.ofHom φ)))) {U₂ : Scheme.{0}}
    (j₂ : U₂ ⟶ bcW₀ D e j₀ φ) [Etale j₂]
    {W'' : Scheme.{0}} (h'' : W'' ⟶ Spec (.of B')) [Etale h''] [IsSeparated h''] [QuasiCompact h'']
    [Etale (bcJ₁ D e j₀ φ j₂ h'')]
    {Sb Zs : Scheme.{0}} (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (ν : ℕ)
    (α : (bcHigher D e φ 2).obj (shriekGen ℓ (j₂ ≫ bcJ₀ D e j₀ φ) ν) ⟶
        shriekGen ℓ (𝟙 (Spec (.of B'))) ν)
    (β : shriekGen ℓ (𝟙 (Spec (.of B'))) ν ⟶
        (bcHigher D e φ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ) ν))
    (hαβ : α ≫ β = (bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j₂ ν)) :
    ∃ (A : (shriek eS).obj ((RfShriek.higher e D.f 2).obj
          (shriekGen ℓ (bcJ₁ D e j₀ φ j₂ h'' ≫ j₀) ν)) ⟶
        shriekGen ℓ (h'' ≫ Spec.map (CommRingCat.ofHom φ) ≫ eS) ν)
      (C : shriekGen ℓ (Spec.map (CommRingCat.ofHom φ) ≫ eS) ν ⟶
        (shriek eS).obj ((RfShriek.higher e D.f 2).obj (shriekGen ℓ j₀ ν))),
      (shriek eS).map ((RfShriek.higher e D.f 2).map
          (shriekGenMap ℓ j₀ (bcJ₁ D e j₀ φ j₂ h'') ν)) =
        A ≫ shriekGenMap ℓ (Spec.map (CommRingCat.ofHom φ) ≫ eS) h'' ν ≫ C := by
  have : IsSeparated (Spec.map (CommRingCat.ofHom φ)) := inferInstance

  have hcond : ((pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'' ≫ j₂ ≫ bcJ₀ D e j₀ φ) ≫
      locJ e D.f (Spec.map (CommRingCat.ofHom φ))) ≫ locF D.f (Spec.map (CommRingCat.ofHom φ)) =
      pullback.snd (j₂ ≫ bcPi D e j₀ φ) h'' ≫ h'' := by
    rw [← pullback.condition]
    simp only [bcPi, bcJ₀, bcE, locJ, locF, Category.assoc]
  let k : pullback (j₂ ≫ bcPi D e j₀ φ) h'' ⟶
      locW (locJ e D.f (Spec.map (CommRingCat.ofHom φ)))
        (locF D.f (Spec.map (CommRingCat.ofHom φ))) h'' :=
    pullback.lift (pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'' ≫ j₂ ≫ bcJ₀ D e j₀ φ)
      (pullback.lift _ (pullback.snd (j₂ ≫ bcPi D e j₀ φ) h'') hcond)
      (by erw [pullback.lift_fst])
  have hk : k ≫ locπ (locJ e D.f (Spec.map (CommRingCat.ofHom φ)))
      (locF D.f (Spec.map (CommRingCat.ofHom φ))) h'' =
      (pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'' ≫ j₂) ≫
        pullback.snd j₀ (locπ e D.f (Spec.map (CommRingCat.ofHom φ))) := by
    simp only [k, locπ, pullback.lift_fst, Category.assoc]
  have : Etale (k ≫ locπ (locJ e D.f (Spec.map (CommRingCat.ofHom φ)))
      (locF D.f (Spec.map (CommRingCat.ofHom φ))) h'') := by
    rw [hk]; infer_instance
  have : Etale k := Etale.of_comp k (locπ (locJ e D.f (Spec.map (CommRingCat.ofHom φ)))
      (locF D.f (Spec.map (CommRingCat.ofHom φ))) h'')
  obtain ⟨A₀, C₀, hAC⟩ := higher_shriekGenMap_factor_of_loc ℓ e D.f
    (Spec.map (CommRingCat.ofHom φ)) hL hL' j₀ j₂ (pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'') h'' k hk ν 2
    α β hαβ
  obtain ⟨I, J, hIJ⟩ := shriek_shriekGenMap ℓ (Spec.map (CommRingCat.ofHom φ) ≫ eS) h'' ν
  have e1 := NatIso.naturality_1 (shriekCompIso (Spec.map (CommRingCat.ofHom φ)) eS)
    (shriekGenMap ℓ (𝟙 (Spec (.of B'))) h'' ν)
  refine ⟨(shriek eS).map A₀ ≫ (shriekCompIso (Spec.map (CommRingCat.ofHom φ)) eS).inv.app _ ≫ I,
    J ≫ (shriekCompIso (Spec.map (CommRingCat.ofHom φ)) eS).hom.app _ ≫ (shriek eS).map C₀, ?_⟩
  change (shriek eS).map ((RfShriek.higher e D.f 2).map (shriekGenMap ℓ j₀
    (pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'' ≫ j₂ ≫
      pullback.fst j₀ (locπ e D.f (Spec.map (CommRingCat.ofHom φ)))) ν)) = _
  rw [hAC, Functor.map_comp, Functor.map_comp,
    show (shriek eS).map ((shriek (Spec.map (CommRingCat.ofHom φ))).map
        (shriekGenMap ℓ (𝟙 (Spec (.of B'))) h'' ν)) =
      (shriek (Spec.map (CommRingCat.ofHom φ)) ⋙ shriek eS).map
        (shriekGenMap ℓ (𝟙 (Spec (.of B'))) h'' ν) from rfl, ← e1, hIJ]
  simp only [Category.assoc]

end E6

/-- The induction step of the fundamental lemma -/
theorem _root_.solution (d : ℕ) (hd : FundamentalLemma ℓ d) {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : TraceFormula.Additivity.LocallyProjective K gS)
    [SmoothOfRelativeDimension d (jCompl iS ≫ gS)]
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (hrel : ∀ (W₀ : Scheme.{0}) (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀] (w₀ : W₀),
      IsClosed ({w₀} : Set W₀) → ∀ ν, RelStepConclusion ℓ D e j₀ ν w₀)
    (ν : ℕ) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀] (w₀ : W₀)
    (hw₀ : IsClosed ({w₀} : Set W₀)) :
    ∃ (W₁ : Scheme.{0}) (j₁ : W₁ ⟶ W₀) (_ : Etale j₁) (w₁ : W₁),
      IsAffine W₁ ∧ IsClosed ({w₁} : Set W₁) ∧ j₁ w₁ = w₀ ∧
      ∀ q p, p + q ≠ 2 * (d + 1) → hcRel D e iS eS (shriekGenMap ℓ j₀ j₁ ν) q p = 0 := by
  obtain ⟨B', _, φ, hφ, U₂, j₂, hj₂, u₂, hU₂, hu₂, hne, α, β, hαβ⟩ := hrel W₀ j₀ w₀ hw₀ ν
  let σ' : Spec (.of B') ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom φ)
  have : Etale σ' := Fib.etale_SpecMap (CommRingCat.ofHom φ) hφ

  let p₂ : U₂ ⟶ Spec (.of B') := j₂ ≫ bcPi D e j₀ φ
  have hu₂c : IsClosed ({u₂} : Set U₂) :=
    isClosed_singleton_of_locallyQuasiFinite (j₂ ≫ pullback.fst j₀ _) u₂
      (by simpa only [Scheme.Hom.comp_apply, hu₂] using hw₀)
  have hloft : LocallyOfFiniteType (σ' ≫ eS ≫ jCompl iS ≫ gS) := by
    have : Smooth (jCompl iS ≫ gS) := SmoothOfRelativeDimension.smooth d _
    infer_instance
  have : JacobsonSpace (Spec (.of B')) :=
    LocallyOfFiniteType.jacobsonSpace (σ' ≫ eS ≫ jCompl iS ≫ gS)
  have : LocallyOfFiniteType p₂ := by
    have : LocallyOfFiniteType D.f := inferInstance
    infer_instance
  have hs'c : IsClosed ({p₂ u₂} : Set (Spec (.of B'))) :=
    p₂.closePoints_subset_preimage_closedPoints hu₂c

  obtain ⟨W'', h'', _, hW'', ⟨s'', hs''⟩, hW⟩ :=
    hd K hℓ Sb Zs gS iS hprojS (Spec (.of B')) (σ' ≫ eS) ν (p₂ u₂) hs'c

  obtain ⟨w₁, hw₁₁, hw₁₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := p₂) (g := h'') u₂ s''
    hs''.symm
  have hj₁w : bcJ₁ D e j₀ φ j₂ h'' w₁ = w₀ := by
    have hw₁₁' : pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'' w₁ = u₂ := hw₁₁
    simp only [bcJ₁, Scheme.Hom.comp_apply, hw₁₁', hu₂]
  refine ⟨pullback p₂ h'', bcJ₁ D e j₀ φ j₂ h'', inferInstance, w₁, inferInstance,
    isClosed_singleton_of_locallyQuasiFinite (bcJ₁ D e j₀ φ j₂ h'') w₁ (by rw [hj₁w]; exact hw₀),
    hj₁w, fun q p hpq ↦ ?_⟩
  have hsm : Smooth (jCompl iS ≫ gS) := SmoothOfRelativeDimension.smooth d _
  have hL := shriekLocProp_elemFib K D fun T τ _ ↦
    isReduced_of_smooth_of_field (τ ≫ eS ≫ jCompl iS ≫ gS)
  have hL' := shriekLocProp_locF_elemFib K D φ hφ fun T τ _ ↦
    isReduced_of_smooth_of_field (τ ≫ σ' ≫ eS ≫ jCompl iS ≫ gS)
  by_cases hq : q = 2
  · subst hq
    have : IsAffine W'' := hW''
    obtain ⟨A, C, hAC⟩ := rel_map_factor_two ℓ D e j₀ φ hL hL' j₂ h'' iS eS ν α β hαβ
    have hp : p ≠ 2 * d := by omega
    rw [hcRel, hAC, hcMap_comp, hcMap_comp, hW p hp]
    simp
  · rw [hcRel, rel_map_eq_zero ℓ D e j₀ φ hL j₂ h'' ν q (hne q hq), Functor.map_zero, hcMap_zero]

end WeilConjectures.PoincareDuality.FundSucc
end

end
