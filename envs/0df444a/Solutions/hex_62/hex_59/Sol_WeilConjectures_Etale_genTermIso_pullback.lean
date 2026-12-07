-- Prove2me | solution 1 for WeilConjectures.Etale.genTermIso_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:48.921205+00:00
-- url     : https://prove2.me/submissions/67bdefd1-ef9b-46b2-9e0f-bc3d04021a27

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genTermIso_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.betaConst_top_cst from Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private betaConst_top_cst from Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction

variable {W V : Scheme.{0}} (b : W ⟶ V) (A : Ab.{1})

theorem betaConst_top_cst_readback (x : A) :
    (betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x :=
  betaConst_top_cst b A x

variable [Etale b]

end WeilConjectures.PoincareDuality.TraceFK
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

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine


namespace WeilConjectures.PoincareDuality.TraceFK

theorem lineKummer_betaConst_cst {X Y : Scheme.{0}} (f : Y ⟶ X)
    (M : Ab.{1}) (T : SmallEtaleSite X) (m : M) :
    (betaConst f M).hom.app (op T) (cst M T m) =
      cst M ((smallEtaleBaseChange f).obj T) m := by
  have h := NatTrans.naturality_apply (betaConst f M).hom (terminal.from T).op
    (cst M (⊤_ SmallEtaleSite X) m)
  rw [cst_map, betaConst_top_cst_readback] at h
  exact h.trans (cst_map M ((smallEtaleBaseChange f).map (terminal.from T)) m)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FundSucc (genTermIso)

open WeilConjectures WeilConjectures.Etale in

/-- Pullback of the generator of the final object -/
theorem _root_.solution {X X' : Scheme.{0}} (w : X' ⟶ X) (N : ℕ)
    (e : (smallEtalePullback w).obj (genSheaf (termObj X) N) ⟶
      genSheaf ((smallEtaleBaseChange w).obj (termObj X)) N)
    (he : (smallEtalePullback w).map (freeToGen N (termObj X)) ≫ e =
      (pullbackFreeIso w (termObj X)).hom ≫ freeToGen N ((smallEtaleBaseChange w).obj (termObj X)))
    (m : (smallEtaleBaseChange w).obj (termObj X) ⟶ termObj X') :
    (smallEtalePullback w).map (genTermIso X N).hom ≫ (constIso w (zmodAb N)).hom =
      e ≫ genHomOf N m ≫ (genTermIso X' N).hom := by
  have : Epi ((smallEtalePullback w).map (freeToGen N (termObj X))) := by
    have := epi_freeToGen N (termObj X)
    infer_instance
  rw [← cancel_epi ((smallEtalePullback w).map (freeToGen N (termObj X))), reassoc_of% he,
    ← cancel_epi (pullbackFreeIso w (termObj X)).inv, Iso.inv_hom_id_assoc,
    ← Category.assoc (freeToGen N ((smallEtaleBaseChange w).obj (termObj X))), ← freeToGen_naturality N m,
    Category.assoc, ← Functor.map_comp_assoc, ← Category.assoc (pullbackFreeIso w (termObj X)).inv]
  apply (homFreeSheafEquiv (smallEtaleSiteTopology X') ((smallEtaleBaseChange w).obj (termObj X)) _).injective
  rw [homFreeSheafEquiv_comp, WeilConjectures.TraceFormula.Proj.homFreeSheafEquiv_pullbackFreeIso_inv,
    homFreeSheafEquiv_comp, homFree_freeToGen, WeilConjectures.PoincareDuality.FundSucc.genTermIso_eSec,
    homFreeSheafEquiv_naturality, homFreeSheafEquiv_comp, homFree_freeToGen,
    WeilConjectures.PoincareDuality.FundSucc.genTermIso_eSec, cst_map]
  have hβ : betaConst w (zmodAb N) = (smallEtalePullbackPushforwardAdjunction w).unit.app _ ≫
      (smallEtalePushforward w).map (constIso w (zmodAb N)).hom :=
    Adjunction.homEquiv_unit _ _ _ _
  have h := ConcreteCategory.congr_hom (congrArg (fun a ↦ a.hom.app (Opposite.op (termObj X))) hβ)
    (cst (zmodAb N) (termObj X) (ULift.up 1))
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [WeilConjectures.PoincareDuality.TraceFK.lineKummer_betaConst_cst] at h
  exact h.symm

end
