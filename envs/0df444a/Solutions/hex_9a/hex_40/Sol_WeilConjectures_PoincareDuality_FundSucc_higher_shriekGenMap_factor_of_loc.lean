-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.higher_shriekGenMap_factor_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:16:14.212013+00:00
-- url     : https://prove2.me/submissions/f26d7e53-4e63-4bb4-81f2-064be63891bf

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.higher_shriekGenMap_factor_of_loc`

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

lemma map_eq_conj {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (c : F ⟶ G)
    {X Y : C} (f : X ⟶ Y) [IsIso (c.app X)] : G.map f = inv (c.app X) ≫ F.map f ≫ c.app Y := by
  rw [c.naturality, IsIso.inv_hom_id_assoc]

end LocUse

section Tors

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma pos_pow_ell (ν : ℕ) : 0 < ℓ ^ (ν + 1) := pow_pos (Fact.out : ℓ.Prime).pos _

lemma isTorsionSheaf_shriek_genSheaf {X Y : Scheme.{0}} (a : Y ⟶ X) [Etale a] (V : Y.Etale)
    (ν : ℕ) : HenselPair.IsTorsionSheaf ((shriek a).obj (TorsionColim.genSheaf V (ℓ ^ (ν + 1)))) :=
  LambdaInj.isTorsionSheaf_of_nsmul_id (pos_pow_ell ℓ ν)
    (TorsionKilling.nsmul_id_map (shriek a) TorsionColim.nsmul_id_genSheaf)

lemma isTorsionSheaf_shriekGen {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) :
    HenselPair.IsTorsionSheaf (shriekGen ℓ j ν) := by
  refine LambdaInj.isTorsionSheaf_of_nsmul_id (pos_pow_ell ℓ ν) ?_
  have h0 : (ℓ ^ (ν + 1)) • 𝟙 (TorsionColim.genSheaf (shriekGenObj j) (ℓ ^ (ν + 1))) = 0 :=
    TorsionColim.nsmul_id_genSheaf
  let e := shriekGenIso ℓ j ν
  rw [← cancel_mono e.hom, Limits.zero_comp, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id e.hom, ← Preadditive.comp_nsmul]
  erw [h0, Limits.comp_zero]

end Tors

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

theorem counit_factor_genHomOf {T : Scheme.{0}} (N : ℕ) {V : T.Etale} (m : V ⟶ termObj T) :
    ∃ a : (shriek V.hom).obj ((restr V.hom).obj (genSheaf (termObj T) N)) ⟶ genSheaf V N,
      (shriekAdj V.hom).counit.app (genSheaf (termObj T) N) = a ≫ genHomOf N m := by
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
  refine ⟨(shriek V.hom).map ψ.hom, ?_⟩
  rw [hgen, ← Category.assoc, ← Functor.map_comp, hφ, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end Counit

theorem counit_eq_shriekGenMap {T T' : Scheme.{0}} (h : T' ⟶ T) [Etale h] (ν : ℕ) :
    ∃ a : (shriek h).obj ((restr h).obj (shriekGen ℓ (𝟙 T) ν)) ⟶ shriekGen ℓ (h ≫ 𝟙 T) ν,
      (shriekAdj h).counit.app (shriekGen ℓ (𝟙 T) ν) = a ≫ shriekGenMap ℓ (𝟙 T) h ν := by
  let N := ℓ ^ (ν + 1)
  let K := TorsionColim.genSheaf (termObj T) N
  let e : shriekGenObj (h ≫ 𝟙 T) ≅ overObj h :=
    MorphismProperty.Over.isoMk (Iso.refl _) (by exact Category.id_comp _)
  let m : overObj h ⟶ termObj T := e.inv ≫ shriekGenObjHom (𝟙 T) h
  obtain ⟨a, ha⟩ : ∃ a : (shriek h).obj ((restr h).obj K) ⟶ TorsionColim.genSheaf (overObj h) N,
      (shriekAdj h).counit.app K = a ≫ genHomOf N m := counit_factor_genHomOf N m
  have hm : genHomOf N (shriekGenObjHom (𝟙 T) h) = (genHomOfIso N e).hom ≫ genHomOf N m := by
    change _ = genHomOf N e.hom ≫ genHomOf N (e.inv ≫ shriekGenObjHom (𝟙 T) h)
    rw [genHomOf_comp, Iso.hom_inv_id_assoc]
  let β : shriekGen ℓ (𝟙 T) ν ≅ K := shriekGenIso ℓ (𝟙 T) ν
  have hε : (shriek h).map ((restr h).map β.hom) ≫ (shriekAdj h).counit.app K =
      (shriekAdj h).counit.app (shriekGen ℓ (𝟙 T) ν) ≫ β.hom :=
    (shriekAdj h).counit.naturality β.hom
  have key : (shriekAdj h).counit.app (shriekGen ℓ (𝟙 T) ν) =
      (shriek h).map ((restr h).map β.hom) ≫ a ≫ genHomOf N m ≫ β.inv := by
    rw [← Category.assoc a, ← ha, ← Category.assoc, hε, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let α : shriekGen ℓ (h ≫ 𝟙 T) ν ≅ TorsionColim.genSheaf (shriekGenObj (h ≫ 𝟙 T)) N :=
    shriekGenIso ℓ (h ≫ 𝟙 T) ν
  have hS : shriekGenMap ℓ (𝟙 T) h ν = α.hom ≫ (genHomOfIso N e).hom ≫ genHomOf N m ≫ β.inv := by
    rw [shriekGenMap_eq, hm]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  refine ⟨(shriek h).map ((restr h).map β.hom) ≫ a ≫ (genHomOfIso N e).inv ≫ α.inv, ?_⟩
  rw [hS]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact key

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

omit [Etale τ] [IsSeparated τ] [QuasiCompact τ] in

theorem factor_through_shriekGenMap (hL' : ShriekLocProp (locF fbar τ)) {T' W₁ : Scheme.{0}}
    (h'' : T' ⟶ T) [Etale h''] [IsSeparated h''] [QuasiCompact h''] (k : W₁ ⟶ locW (locJ j fbar τ) (locF fbar τ) h'') [Etale k] (ν q : ℕ)
    (e₁ : W₁ ⟶ locW j fbar τ) [Etale e₁] (he₁ : e₁ = k ≫ locπ (locJ j fbar τ) (locF fbar τ) h'')
    (Φ : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj (shriekGen ℓ e₁ ν) ⟶
      shriekGen ℓ (𝟙 T) ν) :
    ∃ A₁ : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj (shriekGen ℓ e₁ ν) ⟶
        shriekGen ℓ (h'' ≫ 𝟙 T) ν, Φ = A₁ ≫ shriekGenMap ℓ (𝟙 T) h'' ν := by
  subst he₁
  obtain ⟨c, hc⟩ := hL' h'' (locJ j fbar τ) q
  have : IsIso (c.app (shriekGen ℓ k ν)) := hc _ (isTorsionSheaf_shriekGen ℓ k ν)
  let E := asIso (c.app (shriekGen ℓ k ν))
  obtain ⟨a, ha⟩ := counit_eq_shriekGenMap ℓ h'' ν
  let γ := shriekGenCompIso ℓ k (locπ (locJ j fbar τ) (locF fbar τ) h'') ν
  let Ψ : (shriek h'').obj ((RfShriek.higher (locJ (locJ j fbar τ) (locF fbar τ) h'')
      (locF (locF fbar τ) h'') q).obj (shriekGen ℓ k ν)) ⟶ shriekGen ℓ (𝟙 T) ν :=
    E.hom ≫ (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map γ.inv ≫ Φ
  refine ⟨(RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map γ.hom ≫ E.inv ≫
    (shriek h'').map ((shriekAdj h'').homEquiv _ _ Ψ) ≫ a, ?_⟩
  have hΨ : Ψ = (shriek h'').map ((shriekAdj h'').homEquiv _ _ Ψ) ≫
      (shriekAdj h'').counit.app _ := by
    have h := (shriekAdj h'').homEquiv_counit (g := (shriekAdj h'').homEquiv _ _ Ψ)
    rw [Equiv.symm_apply_apply] at h
    exact h
  simp only [Category.assoc, ← ha]
  rw [← hΨ]
  simp only [Ψ, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Maps of generator sheaves factor after étale base change -/
theorem _root_.solution (hL : ShriekLocProp fbar)
    (hL' : ShriekLocProp (locF fbar τ)) {W₀ U₂ W₁ T' : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀]
    (j₂ : U₂ ⟶ pullback j₀ (locπ j fbar τ)) [Etale j₂] (t : W₁ ⟶ U₂) [Etale t]
    (h'' : T' ⟶ T) [Etale h''] [IsSeparated h''] [QuasiCompact h'']
    (k : W₁ ⟶ locW (locJ j fbar τ) (locF fbar τ) h'') [Etale k]
    (hk : k ≫ locπ (locJ j fbar τ) (locF fbar τ) h'' =
      (t ≫ j₂) ≫ pullback.snd j₀ (locπ j fbar τ)) (ν q : ℕ)
    (α : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj
        (shriekGen ℓ (j₂ ≫ pullback.snd j₀ (locπ j fbar τ)) ν) ⟶ shriekGen ℓ (𝟙 T) ν)
    (β : shriekGen ℓ (𝟙 T) ν ⟶ (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj
        (shriekGen ℓ (pullback.snd j₀ (locπ j fbar τ)) ν))
    (hαβ : α ≫ β = (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
        (shriekGenMap ℓ (pullback.snd j₀ (locπ j fbar τ)) j₂ ν)) :
    ∃ (A : (RfShriek.higher j fbar q).obj
          (shriekGen ℓ ((t ≫ j₂ ≫ pullback.fst j₀ (locπ j fbar τ)) ≫ j₀) ν) ⟶
        (shriek τ).obj (shriekGen ℓ (h'' ≫ 𝟙 T) ν))
      (C : (shriek τ).obj (shriekGen ℓ (𝟙 T) ν) ⟶ (RfShriek.higher j fbar q).obj
        (shriekGen ℓ j₀ ν)),
      (RfShriek.higher j fbar q).map
          (shriekGenMap ℓ j₀ (t ≫ j₂ ≫ pullback.fst j₀ (locπ j fbar τ)) ν) =
        A ≫ (shriek τ).map (shriekGenMap ℓ (𝟙 T) h'' ν) ≫ C := by
  obtain ⟨c, hc⟩ := hL τ j q
  have hX : IsIso (c.app ((shriek (pullback.snd j₀ (locπ j fbar τ))).obj
      (TorsionColim.genSheaf (overObj (t ≫ j₂)) (ℓ ^ (ν + 1))))) :=
    hc _ (isTorsionSheaf_shriek_genSheaf ℓ _ _ ν)
  have hY : IsIso (c.app ((shriek (pullback.snd j₀ (locπ j fbar τ))).obj
      (TorsionColim.genSheaf (termObj (pullback j₀ (locπ j fbar τ))) (ℓ ^ (ν + 1))))) :=
    hc _ (isTorsionSheaf_shriek_genSheaf ℓ _ _ ν)
  have htj : AlgebraicGeometry.Etale (t ≫ j₂) := inferInstance
  obtain ⟨α', β', hm'⟩ := exists_shriekGenMap_eq ℓ (pullback.snd j₀ (locπ j fbar τ)) (t ≫ j₂) ν
  obtain ⟨A₁, hA₁⟩ := factor_through_shriekGenMap ℓ j fbar τ hL' h'' k ν q
    ((t ≫ j₂) ≫ pullback.snd j₀ (locπ j fbar τ)) hk.symm
    ((RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
      (reassocMap ℓ (pullback.snd j₀ (locπ j fbar τ)) j₂ t ν ≫
        shriekGenMap ℓ (j₂ ≫ pullback.snd j₀ (locπ j fbar τ)) t ν) ≫ α)

  have hc : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
      ((shriek (pullback.snd j₀ (locπ j fbar τ))).map
        (genHomOf (ℓ ^ (ν + 1)) (overObjHom (t ≫ j₂)))) =
      ((RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map α'.inv ≫ A₁) ≫
        shriekGenMap ℓ (𝟙 T) h'' ν ≫
          (β ≫ (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map β'.inv) := by
    have h1 : (shriek (pullback.snd j₀ (locπ j fbar τ))).map
        (genHomOf (ℓ ^ (ν + 1)) (overObjHom (t ≫ j₂))) =
        α'.inv ≫ shriekGenMap ℓ (pullback.snd j₀ (locπ j fbar τ)) (t ≫ j₂) ν ≫ β'.inv := by
      rw [hm']; simp
    have hA₁' : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
          (reassocMap ℓ (pullback.snd j₀ (locπ j fbar τ)) j₂ t ν) ≫
        (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
          (shriekGenMap ℓ (j₂ ≫ pullback.snd j₀ (locπ j fbar τ)) t ν) ≫ α =
        A₁ ≫ shriekGenMap ℓ (𝟙 T) h'' ν := by
      rw [← Functor.map_comp_assoc]; exact hA₁
    rw [h1, shriekGenMap_comp_eq ℓ (pullback.snd j₀ (locπ j fbar τ)) j₂ t ν, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, ← hαβ]
    simp only [Category.assoc]
    rw [show (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
          (reassocMap ℓ (pullback.snd j₀ (locπ j fbar τ)) j₂ t ν) ≫
        (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
          (shriekGenMap ℓ (j₂ ≫ pullback.snd j₀ (locπ j fbar τ)) t ν) ≫ α ≫ β ≫
        (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map β'.inv =
        (A₁ ≫ shriekGenMap ℓ (𝟙 T) h'' ν) ≫ β ≫
          (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map β'.inv by
      rw [← hA₁']; simp only [Category.assoc]]
    simp only [Category.assoc]

  have key : ∀ (a' : pullback j₀ (locπ j fbar τ) ⟶ W) [AlgebraicGeometry.Etale a'],
      a' = pullback.snd j₀ (locπ j fbar τ) ≫ locπ j fbar τ →
      ∃ (I : (RfShriek.higher j fbar q).obj (shriekGen ℓ ((t ≫ j₂) ≫ a') ν) ⟶
          (shriek τ).obj ((RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj
            ((shriek (pullback.snd j₀ (locπ j fbar τ))).obj
              (TorsionColim.genSheaf (overObj (t ≫ j₂)) (ℓ ^ (ν + 1))))))
        (J : (shriek τ).obj ((RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj
            ((shriek (pullback.snd j₀ (locπ j fbar τ))).obj
              (TorsionColim.genSheaf (termObj (pullback j₀ (locπ j fbar τ))) (ℓ ^ (ν + 1))))) ⟶
          (RfShriek.higher j fbar q).obj (shriekGen ℓ a' ν)),
        (RfShriek.higher j fbar q).map (shriekGenMap ℓ a' (t ≫ j₂) ν) =
          I ≫ (shriek τ).map ((RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
            ((shriek (pullback.snd j₀ (locπ j fbar τ))).map
              (genHomOf (ℓ ^ (ν + 1)) (overObjHom (t ≫ j₂))))) ≫ J := by
    intro a' _ ha'
    subst ha'
    obtain ⟨απ, βπ, hmπ⟩ := exists_shriekGenMap_eq ℓ
      (pullback.snd j₀ (locπ j fbar τ) ≫ locπ j fbar τ) (t ≫ j₂) ν
    refine ⟨(RfShriek.higher j fbar q).map απ.hom ≫
      (RfShriek.higher j fbar q).map ((shriekCompIso _ (locπ j fbar τ)).hom.app _) ≫
        inv (c.app _), c.app _ ≫
      (RfShriek.higher j fbar q).map ((shriekCompIso _ (locπ j fbar τ)).inv.app _) ≫
        (RfShriek.higher j fbar q).map βπ.hom, ?_⟩
    rw [hmπ, ← NatIso.naturality_2 (shriekCompIso (pullback.snd j₀ (locπ j fbar τ))
      (locπ j fbar τ)) (genHomOf (ℓ ^ (ν + 1)) (overObjHom (t ≫ j₂)))]
    have h3 := map_eq_conj c ((shriek (pullback.snd j₀ (locπ j fbar τ))).map
      (genHomOf (ℓ ^ (ν + 1)) (overObjHom (t ≫ j₂))))
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      show (RfShriek.higher j fbar q).map ((shriek (pullback.snd j₀ (locπ j fbar τ)) ⋙
          shriek (locπ j fbar τ)).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom (t ≫ j₂)))) =
        (shriek (locπ j fbar τ) ⋙ RfShriek.higher j fbar q).map
          ((shriek (pullback.snd j₀ (locπ j fbar τ))).map
            (genHomOf (ℓ ^ (ν + 1)) (overObjHom (t ≫ j₂)))) from rfl, h3]
    simp only [Category.assoc]
    rfl

  have claim : ∀ (j₁' : W₁ ⟶ W₀) [AlgebraicGeometry.Etale j₁'],
      j₁' = (t ≫ j₂) ≫ pullback.fst j₀ (locπ j fbar τ) →
      ∃ (A : (RfShriek.higher j fbar q).obj (shriekGen ℓ (j₁' ≫ j₀) ν) ⟶
          (shriek τ).obj (shriekGen ℓ (h'' ≫ 𝟙 T) ν))
        (C : (shriek τ).obj (shriekGen ℓ (𝟙 T) ν) ⟶ (RfShriek.higher j fbar q).obj
          (shriekGen ℓ j₀ ν)),
        (RfShriek.higher j fbar q).map (shriekGenMap ℓ j₀ j₁' ν) =
          A ≫ (shriek τ).map (shriekGenMap ℓ (𝟙 T) h'' ν) ≫ C := by
    intro j₁' _ hj
    subst hj
    obtain ⟨I, J, hIJ⟩ := key (pullback.fst j₀ (locπ j fbar τ) ≫ j₀) pullback.condition
    refine ⟨(RfShriek.higher j fbar q).map
        (reassocMap ℓ j₀ (pullback.fst j₀ (locπ j fbar τ)) (t ≫ j₂) ν) ≫ I ≫
        (shriek τ).map ((RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map α'.inv ≫ A₁),
      (shriek τ).map (β ≫ (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map β'.inv) ≫ J ≫
        (RfShriek.higher j fbar q).map (shriekGenMap ℓ j₀ (pullback.fst j₀ (locπ j fbar τ)) ν),
      ?_⟩
    rw [shriekGenMap_comp_eq ℓ j₀ (pullback.fst j₀ (locπ j fbar τ)) (t ≫ j₂) ν,
      Functor.map_comp, Functor.map_comp, hIJ, hc]
    simp only [Functor.map_comp, Category.assoc]
  exact claim (t ≫ j₂ ≫ pullback.fst j₀ (locπ j fbar τ)) (Category.assoc _ _ _).symm

end Factor

end WeilConjectures.PoincareDuality.FundSucc
end

end
