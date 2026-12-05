-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.subsingleton_stalk_proj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:48.493442+00:00
-- url     : https://prove2.me/submissions/a4e607ca-10fe-437e-b637-d1396cb3871f

import Mathlib
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_19.hex_41.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosureHeavy
import Theorems.hex_e0.hex_86.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_proj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.subsingleton_stalk_proj`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Additivity

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Stalks of $R^q\bar f_*j_!F$ vanish above twice the fibre dimension at geometric points -/
theorem _root_.solution {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (fbar : P ⟶ S) [IsProper fbar] (K : Type) [Field K] [PerfectField K]
    (hproj : LocallyProjective K fbar) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ fbar).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (F : SmallEtaleAbelianSheaf U) (N : ℕ)
    (hN : (ℓ ^ N) • 𝟙 F = 0) (q : ℕ) (hq : 2 * d < q)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (hs : (S.descResidueField (Scheme.stalkClosedPointTo s)).hom.IsIntegral) :
    Subsingleton (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage fbar q).obj ((shriek j).obj F)))) := by
  have : Nonempty (Spec (.of Ω)) := inferInstanceAs (Nonempty (PrimeSpectrum Ω))
  have : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  obtain ⟨A, _, _, _, u, hu, N0, jP, hjP, hx, hfac⟩ := hproj (s default)
  have := hu
  have := hjP
  have hrange : Set.range s.base ⊆ Set.range u.base := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    exact hx
  obtain ⟨s', rfl⟩ : ∃ s', s' ≫ u = s := ⟨_, IsOpenImmersion.lift_fac u s hrange⟩
  let G := (shriek j).obj F
  let ι := pullback.snd u fbar
  let fA := pullback.fst u fbar
  have : CompactSpace ↥(pullback u fbar : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace fA
  have : QuasiSeparatedSpace ↥(pullback u fbar : Scheme.{0}) :=
    quasiSeparatedSpace_of_quasiSeparated fA
  have hfA : IsProper (pullback.fst u fbar) := by
    rw [← hfac, PN.toSpec_eq_π]
    infer_instance

  let jA := pullback.snd j ι
  let FA := (smallEtalePullback (pullback.fst j ι)).obj F
  let e1 := (sheafFiberPullbackIso u s').app ((higherDirectImage fbar q).obj G)
  let e2 := (Scheme.pointSmallEtale s').sheafFiber.mapIso
    (((restrIsoPullback u).app _).symm ≪≫ higherDirectImageRestrIso u fbar q G ≪≫
      (higherDirectImage fA q).mapIso ((restrIsoPullback ι).app G ≪≫
        (shriekBaseChangeIso j ι).app F))
  have hℓb0 : ∀ (L : Type) [Field L] (σ : Spec (.of L) ⟶ S), (ℓ : L) ≠ 0 := by
    intro L _ σ
    have h1 := hℓ.map σ.appTop.hom
    rw [map_natCast] at h1
    have h2 := h1.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
    rw [map_natCast] at h2
    have h3 : IsUnit (ℓ : L) := h2
    exact h3.ne_zero
  have hℓ0 : ℓ ≠ 0 := fun h ↦ hℓb0 Ω (s' ≫ u) (by rw [h, Nat.cast_zero])
  have hNA : (ℓ ^ N) • 𝟙 FA = 0 := TorsionKilling.nsmul_id_map _ hN
  have hFA : IsTorsionSheaf FA :=
    LambdaInj.isTorsionSheaf_of_nsmul_id (pow_pos (Nat.pos_of_ne_zero hℓ0) N) hNA
  obtain ⟨e3⟩ := stalkEquiv_affine K A jA fA N0 jP hfac s' q FA hFA

  let m := IsLocalRing.maximalIdeal (OSh s')
  let ψ : (OSh s') ⧸ m →+* Ω :=
    Ideal.Quotient.lift m (shToΩ s').hom (fun x hx ↦ (mem_maximalIdeal_iff s' x).1 hx)
  let σ0 : Spec (.of Ω) ⟶ Spec (CommRingCat.of ((OSh s') ⧸ m)) :=
    Spec.map (CommRingCat.ofHom ψ)
  have hσ0 : σ0 ≫ HenselPair.specMk m = HigherDirectImage.Sp.cPt s' := by
    rw [← Spec.map_comp]
    rfl
  have hcomp : (σ0 ≫ HenselPair.specMk m) ≫ ShStalk.tc s' = s' := by rw [hσ0, HigherDirectImage.Sp.cPt_tc]
  let cκ : fibreκ fA s' ⟶ Spec (CommRingCat.of ((OSh s') ⧸ m)) :=
    pullback.snd (pullback.snd fA (ShStalk.tc s')) (HenselPair.specMk m)
  letI : Field ((OSh s') ⧸ m) := inferInstanceAs (Field (HigherDirectImage.Curve.kap s'))
  have : IsSepClosed ((OSh s') ⧸ m) := inferInstanceAs (IsSepClosed (HigherDirectImage.Curve.kap s'))
  have : Subsingleton (Spec (CommRingCat.of ((OSh s') ⧸ m))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ((OSh s') ⧸ m)))
  let κb := AlgebraicClosure ((OSh s') ⧸ m)
  let gκ := fibreκι fA s'
  let jκ := pullback.snd jA gκ
  let Fκ := (smallEtalePullback (pullback.fst jA gκ)).obj FA
  let Gκ := (shriek jκ).obj Fκ
  let g1 := pullback.fst cκ (HigherDirectImage.Res.specBar ((OSh s') ⧸ m))
  let cb := pullback.snd cκ (HigherDirectImage.Res.specBar ((OSh s') ⧸ m))
  let e4 : SmallEtaleCohomology (fibreκ fA s') Gκ q ≃+
      SmallEtaleCohomology _ ((smallEtalePullback g1).obj Gκ) q :=
    (P1Proper.ElemFib.extTopEquiv Gκ q).symm.trans
      ((AddEquiv.ofBijective _ (HigherDirectImage.Res.bijective_res_algebraicClosure cκ Gκ q)).trans
        (P1Proper.ElemFib.extTopEquiv _ q))
  let j' := pullback.snd jκ g1
  let F' := (smallEtalePullback (pullback.fst jκ g1)).obj Fκ
  let e5 := hIso ((shriekBaseChangeIso jκ g1).app Fκ) q
  suffices H : Subsingleton (SmallEtaleCohomology (pullback cκ (HigherDirectImage.Res.specBar ((OSh s') ⧸ m)))
      ((shriek j').obj F') q) from
    by
      have H' : Subsingleton (Sheaf.H ((smallEtalePullback (pullback.fst jκ g1) ⋙
          shriek (pullback.snd jκ g1)).obj Fκ) q) := H
      exact ((e1 ≪≫ e2).addCommGroupIsoToAddEquiv.trans (e3.trans (e4.trans e5))).injective.subsingleton

  let σA : Spec (.of κb) ⟶ Spec (.of A) :=
    (HigherDirectImage.Res.specBar ((OSh s') ⧸ m) ≫ HenselPair.specMk m) ≫ ShStalk.tc s'
  let pA := (g1 ≫ pullback.fst (pullback.snd fA (ShStalk.tc s')) (HenselPair.specMk m)) ≫
    pullback.fst fA (ShStalk.tc s')
  have hP'A : IsPullback pA cb fA σA :=
    ((IsPullback.of_hasPullback cκ (HigherDirectImage.Res.specBar ((OSh s') ⧸ m))).paste_horiz
      (IsPullback.of_hasPullback (pullback.snd fA (ShStalk.tc s')) (HenselPair.specMk m))).paste_horiz
      (IsPullback.of_hasPullback fA (ShStalk.tc s'))
  have hpA : g1 ≫ gκ = pA := (Category.assoc _ _ _).symm
  letI : Algebra A κb := (Spec.preimage σA).hom.toAlgebra
  have hσA : Spec.map (CommRingCat.ofHom (algebraMap A κb)) = σA := by
    rw [← Spec.map_preimage σA]
    rfl
  have hsq2 := ProjSpace.isPullback_map A κb N0
  rw [hσA] at hsq2
  have hw : (pA ≫ jP) ≫ ProjSpace.π A N0 = cb ≫ σA := by
    rw [Category.assoc, ← PN.toSpec_eq_π, hfac]
    exact hP'A.w
  let a : pullback cκ (HigherDirectImage.Res.specBar ((OSh s') ⧸ m)) ⟶ Proj.PS κb N0 := hsq2.lift (pA ≫ jP) cb hw
  have ha1 : a ≫ ProjSpace.map A κb N0 = pA ≫ jP := hsq2.lift_fst _ _ _
  have ha2 : a ≫ ProjSpace.π κb N0 = cb := hsq2.lift_snd _ _ _
  have hsqa : IsPullback pA a jP (ProjSpace.map A κb N0) := by
    refine IsPullback.of_bot ?_ ha1.symm hsq2
    rw [ha2, ← PN.toSpec_eq_π, hfac]
    exact hP'A
  have : IsClosedImmersion a :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsqa inferInstance
  have hP'S : IsPullback (pA ≫ ι) cb fbar (σA ≫ u) :=
    hP'A.paste_horiz (IsPullback.of_hasPullback u fbar).flip
  have hUP := ((IsPullback.of_hasPullback jκ g1).paste_horiz
    (IsPullback.of_hasPullback jA gκ)).paste_horiz (IsPullback.of_hasPullback j ι)
  rw [hpA] at hUP
  have hUS := hUP.paste_vert hP'S

  let s1 : Spec (CommRingCat.of ((OSh s') ⧸ m)) ⟶ S := HenselPair.specMk m ≫ ShStalk.tc s' ≫ u
  have hs1 : σ0 ≫ s1 = s' ≫ u := by
    simp only [s1]
    rw [← Category.assoc, ← Category.assoc, hcomp]
  let φ1 := S.descResidueField (Scheme.stalkClosedPointTo s1)
  have hf1 : Spec.map φ1 ≫ S.fromSpecResidueField _ = s1 :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ S s1
  have hs' : s' ≫ u = Spec.map (φ1 ≫ CommRingCat.ofHom ψ) ≫ S.fromSpecResidueField _ := by
    rw [Spec.map_comp, Category.assoc, hf1]
    exact hs1.symm
  rw [hs'] at hs
  have hint1 := (isIntegral_descResidueField_iff _ _).1 hs
  rw [CommRingCat.hom_comp] at hint1
  have hφ1 : φ1.hom.IsIntegral :=
    RingHom.IsIntegral.tower_bot _ _ (RingHom.injective _) hint1
  have hsb : σA ≫ u = Spec.map (φ1 ≫ CommRingCat.ofHom (algebraMap _ κb)) ≫
      S.fromSpecResidueField _ := by
    rw [Spec.map_comp, Category.assoc (Spec.map _), hf1]
    simp only [σA, s1, Category.assoc]
    rfl
  have hintb : (S.descResidueField (Scheme.stalkClosedPointTo (σA ≫ u))).hom.IsIntegral := by
    rw [hsb, isIntegral_descResidueField_iff, CommRingCat.hom_comp]
    exact RingHom.IsIntegral.trans _ _ hφ1 fun x ↦ Algebra.IsIntegral.isIntegral x
  have hdimU' : topologicalKrullDim ↥(pullback jκ g1) ≤ d := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ hUS.isoPullback.hom.homeomorph.isHomeomorph]
    exact topologicalKrullDim_pullback_field_le (j ≫ fbar) (σA ≫ u) hintb d (hd _)
  have hN' : (ℓ ^ N) • 𝟙 F' = 0 :=
    TorsionKilling.nsmul_id_map _ (TorsionKilling.nsmul_id_map _ hNA)
  exact subsingleton_H_shriek_proj j' cb a d hdimU' ℓ (hℓb0 κb (σA ≫ u)) F' N hN' q hq

end WeilConjectures.Etale.RfShriek
end

end
