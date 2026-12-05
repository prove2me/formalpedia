-- Prove2me | solution 1 for WeilConjectures.P1Proper.TorsorClass.exists_lifts_descAlg_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:20.41309+00:00
-- url     : https://prove2.me/submissions/4b6b56a2-3496-4843-bc84-ab75457b6716

import Mathlib
import Definitions.hex_1e.hex_d0.Def_WeilConjectures_P1Proper_TorsorClassAffine
import Theorems.hex_49.hex_f7.Thm_WeilConjectures_Etale_Torsor_hind_add_gind

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.TorsorClass.exists_lifts_descAlg_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale TensorProduct

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe u

section Tors

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)
  {S : Type u} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] (E : TorsorCocycle R S ι)

variable [Module.Flat R S] [Algebra.Etale R S]

variable {M : Ab.{u + 1}}

end Tors

section Taut

variable {R : Type u} [CommRing R] {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))}
  {x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))}

/-- The tautological section on the descended algebra -/
theorem _root_.solution (hx : WeilConjectures.Etale.Torsor.Lifts s x) :
    ∃ z : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ (Cd hx)))),
      WeilConjectures.Etale.Torsor.Lifts s z ∧
      (Sq (coef ι)).X₂.obj.map (homOf θ (Algebra.TensorProduct.includeRight :
          Cd hx →ₐ[R] S ⊗[R] Cd hx)).op z =
        (Sq (coef ι)).X₂.obj.map (homOf θ (Algebra.TensorProduct.includeLeft (S := R) :
          S →ₐ[R] S ⊗[R] Cd hx)).op x + (Sq (coef ι)).f.hom.app _ (hLCf hx) := by
  set E := cocycleOf hx with hE
  let C := Cd hx
  let M := LocConstU.LC (X := Z) (coef ι)
  let incR : C →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeRight
  let incL : S →ₐ[R] S ⊗[R] C := Algebra.TensorProduct.includeLeft (S := R)
  let p : obj θ (S ⊗[R] C) ⟶ obj θ C := homOf θ incR
  let q : obj θ (S ⊗[R] C) ⟶ obj θ S := homOf θ incL
  let Φi : (ι → S) →+* S ⊗[R] C := (descEquiv E).symm.toAlgHom.toRingHom
  let fam : ι → S ⊗[R] C := fun a ↦ Φi (Pi.single a 1)
  have hfam : IsOrthFamily fam := (isOrthFamily_single (S := S)).map Φi
  let hLC : ToType (M.obj.obj (op (obj θ (S ⊗[R] C)))) := (lcOf hfam).map ULift.up
  let y := (Sq (coef ι)).X₂.obj.map q.op x + (Sq (coef ι)).f.hom.app _ hLC

  have key : ∀ (Y : Z.Etale) (a b : Y ⟶ obj θ (S ⊗[R] C)), a ≫ p = b ≫ p →
      ∀ y₀ : Y.left, (dlt hx (b ≫ q) (a ≫ q)) y₀ + lcv (M.obj.map a.op hLC) y₀ -
        lcv (M.obj.map b.op hLC) y₀ = 0 := by
    intro Y a b hab y₀
    let K := Y.left.residueField y₀
    let ρa : S ⊗[R] C →+* K := ptMap a.left y₀
    let ρb : S ⊗[R] C →+* K := ptMap b.left y₀
    let c := pairHom (b ≫ q) (a ≫ q)
    let σ : S ⊗[R] S →+* K := ptMap c.left y₀
    have hφ : ∀ t : C, ρa (1 ⊗ₜ t) = ρb (1 ⊗ₜ t) := by
      intro t
      have e1 := ptMap_comp_Spec_map a.left (CommRingCat.ofHom incR.toRingHom) y₀
      have e2 := ptMap_comp_Spec_map b.left (CommRingCat.ofHom incR.toRingHom) y₀
      have hl : a.left ≫ Spec.map (CommRingCat.ofHom incR.toRingHom) =
          b.left ≫ Spec.map (CommRingCat.ofHom incR.toRingHom) := congrArg (fun k ↦ k.left) hab
      rw [hl] at e1
      have := DFunLike.congr_fun (e1.symm.trans e2) t
      exact this
    have hσ : ∀ (k : Y ⟶ obj θ S) (φ : S →ₐ[R] S ⊗[R] S), c ≫ homOf θ φ = k →
        ∀ t : S, σ (φ t) = ptMap k.left y₀ t := by
      intro k φ hk t
      have e1 := ptMap_comp_Spec_map c.left (CommRingCat.ofHom φ.toRingHom) y₀
      have hl : c.left ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = k.left :=
        congrArg (fun k ↦ k.left) hk
      rw [hl] at e1
      exact (DFunLike.congr_fun e1 t).symm
    have hq : ∀ (k : Y ⟶ obj θ (S ⊗[R] C)) (t : S),
        ptMap (k ≫ q).left y₀ t = ptMap k.left y₀ (t ⊗ₜ 1) := by
      intro k t
      have e1 := ptMap_comp_Spec_map k.left (CommRingCat.ofHom incL.toRingHom) y₀
      exact DFunLike.congr_fun e1 t
    have hσ₁ : ∀ t : S, σ (t ⊗ₜ 1) = ρb (t ⊗ₜ 1) := fun t ↦
      (hσ (b ≫ q) (inl R S) (pairHom_inl _ _) t).trans (hq b t)
    have hσ₂ : ∀ t : S, σ (1 ⊗ₜ t) = ρa (t ⊗ₜ 1) := fun t ↦
      (hσ (a ≫ q) (inr R S) (pairHom_inr _ _) t).trans (hq a t)
    have hmain := hind_add_gind E ρa ρb σ hφ hσ₁ hσ₂
    have vd : (dlt hx (b ≫ q) (a ≫ q)) y₀ = ULift.up (gind E σ) := by
      have hd : dlt hx (pairHom (b ≫ q) (a ≫ q) ≫ homOf θ (inl R S))
          (pairHom (b ≫ q) (a ≫ q) ≫ homOf θ (inr R S)) = dlt hx (b ≫ q) (a ≫ q) := by
        rw [pairHom_inl, pairHom_inr]
      rw [← hd, dlt_comp]
      change ULift.up (gFun hx (inl R S) (inr R S) (c.left y₀)) = _
      congr 1
      exact idemOf_apply_eq_idx (gFun hx (inl R S) (inr R S)) c.left y₀
    have vh : ∀ k : Y ⟶ obj θ (S ⊗[R] C),
        lcv (M.obj.map k.op hLC) y₀ = ULift.up (hind E (ptMap k.left y₀)) := by
      intro k
      change ULift.up (lcOf hfam (k.left y₀)) = _
      congr 1
      exact (lcOf_apply_eq_idx hfam k.left y₀).trans
        ((hfam.map (ptMap k.left y₀)).eq_idx (ind_spec ((ptMap k.left y₀).comp Φi))).symm
    rw [vd, vh, vh, ← hmain]
    apply ULift.ext
    change gind E σ + hind E ρa - (hind E ρa + gind E σ) = 0
    abel
  have hcompat : ∀ (Y : Z.Etale) (a b : Y ⟶ obj θ (S ⊗[R] C)), a ≫ p = b ≫ p →
      (Sq (coef ι)).X₂.obj.map a.op y = (Sq (coef ι)).X₂.obj.map b.op y := by
    intro Y a b hab
    rw [← sub_eq_zero]
    let D : ToType (M.obj.obj (op Y)) := dlt hx (b ≫ q) (a ≫ q)
    let L : ToType (M.obj.obj (op Y)) := D + M.obj.map a.op hLC - M.obj.map b.op hLC
    have hL : L = 0 := by
      have : lcv L = 0 := LocallyConstant.ext fun y₀ ↦ key Y a b hab y₀
      exact this
    have hy : ∀ k : Y ⟶ obj θ (S ⊗[R] C), (Sq (coef ι)).X₂.obj.map k.op y =
        (Sq (coef ι)).X₂.obj.map (k ≫ q).op x +
          (Sq (coef ι)).f.hom.app _ (M.obj.map k.op hLC) := by
      intro k
      simp only [y, map_add]
      rw [NatTrans.naturality_apply, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    have e : (Sq (coef ι)).X₂.obj.map a.op y - (Sq (coef ι)).X₂.obj.map b.op y =
        (Sq (coef ι)).f.hom.app _ L := by
      rw [hy, hy]
      simp only [L, D, map_sub, map_add]
      rw [show (Sq (coef ι)).f.hom.app (op Y) (dlt hx (b ≫ q) (a ≫ q)) = _ from f_dlt hx _ _]
      abel
    rw [e, hL, map_zero]
  have hcov : Set.range p.left = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro P
    obtain ⟨Q, hQ⟩ := surjective_comap_includeRight (R := R) (S := S) (C := C) P
    exact ⟨Q, (homOf_left_apply incR Q).trans hQ⟩
  obtain ⟨z, hz⟩ := exists_glue_single _ p hcov y hcompat
  refine ⟨z, ?_, hz⟩
  apply eq_of_single _ p hcov
  rw [← NatTrans.naturality_apply, hz]
  simp only [y, map_add]
  have h0 : (Sq (coef ι)).g.hom.app _ ((Sq (coef ι)).f.hom.app _ hLC) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    change ((Sq (coef ι)).f ≫ (Sq (coef ι)).g).hom.app _ _ = 0
    rw [(Sq (coef ι)).zero]
    rfl
  rw [h0, add_zero, g_map_of_lifts hx, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp, toTop_unique (p ≫ toTop _) (toTop _)]

end Taut

end WeilConjectures.P1Proper.TorsorClass
end

end
