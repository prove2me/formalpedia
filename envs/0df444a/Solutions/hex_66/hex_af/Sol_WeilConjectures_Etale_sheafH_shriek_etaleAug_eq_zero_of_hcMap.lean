-- Prove2me | solution 1 for WeilConjectures.Etale.sheafH_shriek_etaleAug_eq_zero_of_hcMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:32.418146+00:00
-- url     : https://prove2.me/submissions/c9754d39-f6ed-4834-b2b4-f7abf599e368

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sheafH_shriek_etaleAug_eq_zero_of_hcMap`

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

section Zero

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

lemma comp_mk₀_comp {Z A B B' : C} {n : ℕ} (x : Ext Z A n) (a : A ⟶ B) (b : B ⟶ B') :
    x.comp (Ext.mk₀ (a ≫ b)) (add_zero n) =
      (x.comp (Ext.mk₀ a) (add_zero n)).comp (Ext.mk₀ b) (add_zero n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma comp_mk₀_eq_zero_iff {Z A A' B B' : C} (α : A ≅ A') (p : A' ⟶ B') (β : B' ≅ B)
    (n : ℕ) :
    (∀ x : Ext Z A n, x.comp (Ext.mk₀ (α.hom ≫ p ≫ β.hom)) (add_zero n) = 0) ↔
      ∀ y : Ext Z A' n, y.comp (Ext.mk₀ p) (add_zero n) = 0 := by
  constructor
  · intro H y
    have h1 := H (y.comp (Ext.mk₀ α.inv) (add_zero n))
    rw [comp_mk₀_comp, comp_mk₀_comp, ← comp_mk₀_comp (a := α.inv), Iso.inv_hom_id,
      Ext.comp_mk₀_id] at h1
    have h2 := congrArg (fun z ↦ z.comp (Ext.mk₀ β.inv) (add_zero n)) h1
    simp only [Ext.zero_comp] at h2
    rwa [← comp_mk₀_comp, Iso.hom_inv_id, Ext.comp_mk₀_id] at h2
  · intro H x
    rw [comp_mk₀_comp, comp_mk₀_comp, H, Ext.zero_comp]

lemma hcMap_eq_zero_iff {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : F ⟶ G) (r : ℕ) :
    hcMap i p r = 0 ↔ ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r,
      x.comp (Ext.mk₀ ((shriek (jCompl i)).map p)) (add_zero r) = 0 := by
  rw [AddMonoidHom.ext_iff]
  rfl

end Zero

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.FundSucc.RestrConst

variable {W V : Scheme.{0}} (b : W ⟶ V) (A : Ab.{1})

set_option backward.isDefEq.respectTransparency.types false in
private theorem betaConst_top_cst (x : A) :
    (betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let e := PreservesTerminal.iso (smallEtaleBaseChange b)
  let G := const W A
  have h := ConcreteCategory.congr_hom (betaConst_unit b A) x
  rw [ConcreteCategory.comp_apply, constAdj_homEquiv_apply, tsIso_app,
    ← Adjunction.homEquiv_id, constAdj_homEquiv_apply] at h
  have hh : G.obj.map e.inv.op
      ((betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x)) =
      cst A (⊤_ SmallEtaleSite W) x := by
    exact h
  apply (ConcreteCategory.bijective_of_isIso (G.obj.map e.inv.op)).1
  exact hh.trans (cst_map A e.inv x).symm

variable [Etale b]

set_option backward.isDefEq.respectTransparency.types false in
private theorem betaConst_eq_restr_unit :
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
private theorem restrConstIso_bc_top (x : A) :
    (restrConstIso b A).hom.hom.app (op ((smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)))
      (cst A ((etaleMap b).obj ((smallEtaleBaseChange b).obj (⊤_ _))) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let T := (⊤_ SmallEtaleSite V)
  let ψ := (restrConstIso b A).hom
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A T x)) (betaConst_eq_restr_unit b A)
  change _ = ψ.hom.app (op ((smallEtaleBaseChange b).obj T))
    ((const V A).obj.map ((etaleMapAdj b).counit.app T).op (cst A T x)) at h
  exact (congrArg (ψ.hom.app (op ((smallEtaleBaseChange b).obj T)))
    (cst_map A ((etaleMapAdj b).counit.app T) x)).symm.trans
      (h.symm.trans (betaConst_top_cst b A x))

set_option backward.isDefEq.respectTransparency.types false in

theorem restrConstIso_cst (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).hom.hom.app (op T) (cst A ((etaleMap b).obj T) x) = cst A T x := by
  let T₀ := (smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)
  let ρ := (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange b) (⊤_ SmallEtaleSite V)).from T
  let ψ := (restrConstIso b A).hom
  have h := NatTrans.naturality_apply ψ.hom ρ.op (cst A ((etaleMap b).obj T₀) x)
  change ψ.hom.app (op T)
      ((const V A).obj.map ((etaleMap b).map ρ).op (cst A ((etaleMap b).obj T₀) x)) =
    (const W A).obj.map ρ.op (ψ.hom.app (op T₀) (cst A ((etaleMap b).obj T₀) x)) at h
  rw [cst_map, restrConstIso_bc_top b A x, cst_map] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in

theorem restrConstIso_inv_cst (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).inv.hom.app (op T) (cst A T x) =
      cst A ((etaleMap b).obj T) x := by
  let e := restrConstIso b A
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A ((etaleMap b).obj T) x)) e.hom_inv_id
  change e.inv.hom.app (op T) (e.hom.hom.app (op T) (cst A ((etaleMap b).obj T) x)) =
    cst A ((etaleMap b).obj T) x at h
  rw [restrConstIso_cst b A] at h
  exact h

end WeilConjectures.PoincareDuality.FundSucc.RestrConst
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

end LocUse

section Gen

variable (ℓ : ℕ) [Fact ℓ.Prime] {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j]
  (fbar : P ⟶ S) {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end Gen

section Factor

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Counit

open TorsionColim Opposite

lemma cAdj_homEquiv_apply' {X : Scheme.{0}} (V : X.Etale) (A : Ab.{1})
    (F : SmallEtaleAbelianSheaf V.left) (f : const V.left A ⟶ F) (k : A) :
    (cAdj V).homEquiv A F f k = f.hom.app (op (termObj V.left)) (cst A (termObj V.left) k) := by
  rw [Adjunction.homEquiv_unit]
  rfl

lemma genTermIso_eSec (T : Scheme.{0}) (N : ℕ) :
    (genTermIso T N).hom.hom.app (op (termObj T)) (eSec (termObj T) N) =
      cst (zmodAb N) (termObj T) (ULift.up 1) := by
  let V := termObj T
  let κ : genSheaf V N ⟶ const T (zmodAb N) := (genTermIso T N).hom
  have h1 : (shriekAdj V.hom).unit.app (const V.left (zmodAb N)) ≫ (restr V.hom).map κ =
      (RestrConst.restrConstIso V.hom (zmodAb N)).inv :=
    ((shriekAdj V.hom).homEquiv_unit (f := κ)).symm.trans (Equiv.apply_symm_apply _ _)
  have h2 := congrArg
    (fun f ↦ f.hom.app (op (termObj V.left)) (cst (zmodAb N) (termObj V.left) (ULift.up 1))) h1
  change κ.hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) =
    (RestrConst.restrConstIso V.hom (zmodAb N)).inv.hom.app (op (termObj V.left))
      (cst (zmodAb N) (termObj V.left) (ULift.up 1)) at h2
  rw [RestrConst.restrConstIso_inv_cst] at h2
  change κ.hom.app (op V) ((genSheaf V N).obj.map (isoTop V).inv.op (eSec' V N)) = _
  rw [NatTrans.naturality_apply κ.hom, h2, cst_map]

end Counit

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end Factor

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

namespace WeilConjectures.Etale.RSE3r

open WeilConjectures.PoincareDuality.FundSucc Opposite

theorem genHomOf_eq_counit {T : Scheme.{0}} (N : ℕ) {V : T.Etale} (m : V ⟶ termObj T) :
    genHomOf N m = (shriek V.hom).map
        ((restr V.hom).mapIso (genTermIso T N) ≪≫ RestrConst.restrConstIso V.hom (zmodAb N)).inv ≫
      (shriekAdj V.hom).counit.app (genSheaf (termObj T) N) := by
  let K := genSheaf (termObj T) N
  let t : ToType (K.obj.obj (op V)) := K.obj.map m.op (eSec (termObj T) N)
  have ht : N • t = 0 := by rw [← map_nsmul, nsmul_eSec, map_zero]
  let φ₀ : const V.left (zmodAb N) ⟶ (restr V.hom).obj K :=
    ((cAdj V).homEquiv _ _).symm (zmodHom N (tTop t) (nsmul_tTop ht))
  have hgen : genHomOf N m = (shriek V.hom).map φ₀ ≫ (shriekAdj V.hom).counit.app K :=
    (shriekAdj V.hom).homEquiv_counit (g := φ₀)
  let ψ : (restr V.hom).obj K ≅ const V.left (zmodAb N) :=
    (restr V.hom).mapIso (genTermIso T N) ≪≫ RestrConst.restrConstIso V.hom (zmodAb N)
  have hψ : φ₀ ≫ ψ.hom = 𝟙 _ := by
    apply ((cAdj V).homEquiv _ _).injective
    apply zmodAb_hom_ext
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, cAdj_homEquiv_apply']
    change ψ.hom.hom.app (op (termObj V.left)) (zmodHom N (tTop t) (nsmul_tTop ht) (ULift.up 1)) =
      cst (zmodAb N) (termObj V.left) (ULift.up 1)
    rw [zmodHom_one]
    change (RestrConst.restrConstIso V.hom (zmodAb N)).hom.hom.app (op (termObj V.left))
      ((genTermIso T N).hom.hom.app (op ((etaleMap V.hom).obj (termObj V.left)))
        (K.obj.map (isoTop V).hom.op (K.obj.map m.op (eSec (termObj T) N)))) = _
    rw [NatTrans.naturality_apply (genTermIso T N).hom.hom,
      NatTrans.naturality_apply (genTermIso T N).hom.hom, genTermIso_eSec, cst_map, cst_map,
      RestrConst.restrConstIso_cst]
    rfl
  have hφ : φ₀ = ψ.inv := (Iso.comp_hom_eq_id ψ).mp hψ
  rw [hgen, hφ]

end WeilConjectures.Etale.RSE3r

open WeilConjectures.Etale.RSE3r WeilConjectures.PoincareDuality.FundSucc in

theorem WeilConjectures.Etale.RSE3r.hcMap_shriekGenMap_eq_zero_iff_etaleAug
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {V₁ W : Scheme.{0}} (g : V₁ ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] (ν r : ℕ) :
    hcMap i (shriekGenMap ℓ g h ν) r = 0 ↔ ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj ((shriek g).obj
        ((shriek h).obj (const W (zmodAb (ℓ ^ (ν + 1))))))) r,
      x.comp (Ext.mk₀ ((shriek (jCompl i)).map ((shriek g).map
        (etaleAug h (zmodAb (ℓ ^ (ν + 1))))))) (add_zero r) = 0 := by
  let N := ℓ ^ (ν + 1)
  let A := zmodAb N
  let τ := genTermIso V₁ N
  let eA : (restr h).obj (const V₁ A) ≅ const W A := (restrIsoPullback h).app (const V₁ A) ≪≫ constIso h A
  let ψ := (restr h).mapIso (genTermIso V₁ N) ≪≫ RestrConst.restrConstIso h A
  let γ : const W A ≅ const W A := ψ.symm ≪≫ (restr h).mapIso τ ≪≫ eA

  have hc : genHomOf N (overObjHom h) = (shriek h).map γ.hom ≫ etaleAug h A ≫ τ.inv := by
    rw [genHomOf_eq_counit N (overObjHom h)]
    have hnat := (shriekAdj h).counit.naturality τ.hom
    simp only [Functor.comp_map, Functor.id_map] at hnat
    have hε : (shriekAdj h).counit.app (genSheaf (termObj V₁) N) =
        (shriek h).map ((restr h).map τ.hom) ≫ (shriekAdj h).counit.app (const V₁ A) ≫ τ.inv := by
      rw [reassoc_of% hnat, Iso.hom_inv_id, Category.comp_id]
    change (shriek h).map ψ.inv ≫ (shriekAdj h).counit.app (genSheaf (termObj V₁) N) = _
    rw [hε]
    simp only [γ, eA, etaleAug, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      CategoryTheory.Functor.map_comp, Category.assoc]
    simp only [Iso.trans_inv, CategoryTheory.Functor.map_comp, Category.assoc,
      CategoryTheory.Iso.map_hom_inv_id_assoc]
  obtain ⟨α, β, hm⟩ := exists_shriekGenMap_eq ℓ g h ν
  let α' := (shriek (jCompl i)).mapIso (α ≪≫ (shriek g).mapIso ((shriek h).mapIso γ))
  let β' := (shriek (jCompl i)).mapIso ((shriek g).mapIso τ.symm ≪≫ β)
  have hmap : (shriek (jCompl i)).map (shriekGenMap ℓ g h ν) =
      α'.hom ≫ (shriek (jCompl i)).map ((shriek g).map (etaleAug h A)) ≫ β'.hom := by
    rw [hm]
    change (shriek (jCompl i)).map (α.hom ≫ (shriek g).map (genHomOf N (overObjHom h)) ≫ β.hom) = _
    rw [hc]
    erw [CategoryTheory.Functor.map_comp (shriek g), CategoryTheory.Functor.map_comp (shriek g)]
    simp only [α', β', CategoryTheory.Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  rw [hcMap_eq_zero_iff, hmap]
  exact comp_mk₀_eq_zero_iff α' _ β' r

open WeilConjectures.PoincareDuality in
open WeilConjectures WeilConjectures.Etale in

/-- Vanishing on compactly supported cohomology transported to an étale chart -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc Ws V U : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    (as : Ws ⟶ Xb) [AlgebraicGeometry.Etale as] (e : Ws ≅ (openCompl i).toScheme)
    (he : e.hom ≫ jCompl i = as) (J : V ⟶ Ws) [AlgebraicGeometry.Etale J] (h : U ⟶ V)
    [AlgebraicGeometry.Etale h] (ν q : ℕ) (H : hcMap i (shriekGenMap ℓ (J ≫ e.hom) h ν) q = 0) :
    Sheaf.H.map ((shriek as).map ((shriek J).map (etaleAug h (Lam.{0} ℓ ν)))) q = 0 := by
  subst he
  have H' := (WeilConjectures.Etale.RSE3r.hcMap_shriekGenMap_eq_zero_iff_etaleAug ℓ i (J ≫ e.hom) h ν q).1 H
  let m := etaleAug h (Lam.{0} ℓ ν)
  let y := (shriek J).map m
  let N1 := shriekCompIso J e.hom
  let N2 := shriekCompIso e.hom (jCompl i)
  have h1 : (shriek (J ≫ e.hom)).map m = N1.hom.app _ ≫ (shriek e.hom).map y ≫ N1.inv.app _ := by
    exact (NatIso.naturality_2 N1 m).symm
  have h2 : (shriek (jCompl i)).map ((shriek e.hom).map y) =
      N2.inv.app _ ≫ (shriek (e.hom ≫ jCompl i)).map y ≫ N2.hom.app _ := by
    exact (NatIso.naturality_1 N2 y).symm
  let X₀ := (shriek h).obj (const U (Lam.{0} ℓ ν))
  let X₁ := const V (Lam.{0} ℓ ν)
  let α := (shriek (jCompl i)).mapIso (N1.app X₀) ≪≫ (N2.app ((shriek J).obj X₀)).symm
  let β := N2.app ((shriek J).obj X₁) ≪≫ (shriek (jCompl i)).mapIso (N1.app X₁).symm
  have hX : (shriek (jCompl i)).map ((shriek (J ≫ e.hom)).map m) =
      α.hom ≫ (shriek (e.hom ≫ jCompl i)).map y ≫ β.hom := by
    rw [h1, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    simp only [α, β, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, Iso.app_hom,
      Iso.app_inv, Category.assoc]
    erw [h2]
    simp only [Category.assoc]
    rfl
  have hz := (comp_mk₀_eq_zero_iff α ((shriek (e.hom ≫ jCompl i)).map y) β q).1 (by
    intro x
    rw [← hX]
    exact H' x)
  ext x
  rw [Sheaf.H.map_apply]
  exact hz x
end

end
