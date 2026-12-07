-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stage_res1_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:54:02.306879+00:00
-- url     : https://prove2.me/submissions/8c7d0839-3f9a-422c-8553-158fb56ff02e

import Mathlib
import Definitions.hex_83.hex_b7.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefs
import Theorems.hex_df.hex_ee.Thm_WeilConjectures_Etale_exists_finite_separable_res1_eq_zero
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_cf.hex_f9.Thm_WeilConjectures_Etale_normalization_and_tHens_tensor_normal
import Theorems.hex_2f.hex_b7.Thm_WeilConjectures_Etale_res1_comp
import Theorems.hex_32.hex_75.Thm_WeilConjectures_Etale_tHens_tensor_equiv_henselianOrigin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stage_res1_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.SepLimit

namespace WeilConjectures.Etale

private theorem exists_stage_equiv (A' : Type) [CommRing A'] [HenselianLocalRing A']
    (F : Type) [Field F] [Algebra A' F] (C : Type) [CommRing C] [Algebra F C] (L : Type) [Field L]
    [Algebra F L] [Algebra A' L] [IsScalarTower A' F L] (AL : Type) [CommRing AL] [IsLocalRing AL]
    [Algebra A' AL] [Module.Finite A' AL] [Algebra AL L] [IsScalarTower A' AL L] :
    letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
    letI : Algebra AL (THens AL (maximalIdeal AL)) := (tBase AL (maximalIdeal AL)).toAlgebra
    ∀ _ : C ≃ₐ[F] F ⊗[A'] THens A' (maximalIdeal A'),
    ∃ Φ : C ⊗[F] L ≃+* L ⊗[AL] THens AL (maximalIdeal AL),
      ∀ a : AL, Φ (Algebra.TensorProduct.includeRight (R := F) (A := C) (B := L)
        (algebraMap AL L a)) =
        Algebra.TensorProduct.includeRight (R := AL) (A := L) (tBase AL (maximalIdeal AL) a) := by
  letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
  letI : Algebra AL (THens AL (maximalIdeal AL)) := (tBase AL (maximalIdeal AL)).toAlgebra
  intro eC
  set H' := THens A' (maximalIdeal A')
  set HL := THens AL (maximalIdeal AL)
  obtain ⟨e, he, -⟩ := tHens_tensor_equiv_henselianOrigin A' AL
  obtain ⟨eo⟩ := exists_pairHenselization_origin_algEquiv AL
  let θ : AL ⊗[A'] H' ≃+* HL :=
    (Algebra.TensorProduct.comm A' AL H').toRingEquiv.trans (e.trans eo.symm.toRingEquiv)
  have hθ : ∀ a : AL, θ (algebraMap AL (AL ⊗[A'] H') a) = algebraMap AL HL a := fun a ↦ by
    change eo.symm (e (Algebra.TensorProduct.comm A' AL H' (a ⊗ₜ 1))) = _
    rw [Algebra.TensorProduct.comm_tmul, he]
    change eo.symm (algebraMap AL[X] _ (Polynomial.C a)) = _
    rw [eo.symm.commutes]
    rfl
  let Θ : AL ⊗[A'] H' ≃ₐ[AL] HL := AlgEquiv.ofRingEquiv (f := θ) hθ
  let e1 := Algebra.TensorProduct.comm F (F ⊗[A'] H') L
  let e2 := Algebra.TensorProduct.cancelBaseChange A' F L L H'
  let e3 := Algebra.TensorProduct.cancelBaseChange A' AL L L H'
  let e4 : L ⊗[AL] (AL ⊗[A'] H') ≃ₐ[L] L ⊗[AL] HL :=
    Algebra.TensorProduct.congr AlgEquiv.refl Θ
  let e0 : C ⊗[F] L ≃ₐ[F] (F ⊗[A'] H') ⊗[F] L := Algebra.TensorProduct.congr eC AlgEquiv.refl
  refine ⟨e0.toRingEquiv.trans (e1.toRingEquiv.trans (e2.toRingEquiv.trans
    (e3.symm.toRingEquiv.trans e4.toRingEquiv))), fun a ↦ ?_⟩
  have he0 : e0 ((1 : C) ⊗ₜ[F] algebraMap AL L a) = (1 : F ⊗[A'] H') ⊗ₜ[F] algebraMap AL L a := by
    change Algebra.TensorProduct.congr eC AlgEquiv.refl _ = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    simp
  change e4 (e3.symm (e2 (e1 (e0 ((1 : C) ⊗ₜ[F] algebraMap AL L a))))) = _
  rw [he0, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, ← Algebra.TensorProduct.one_def]
  change algebraMap AL L a ⊗ₜ[AL] Θ 1 = _
  rw [map_one]
  change algebraMap AL L a ⊗ₜ[AL] (1 : HL) = (1 : L) ⊗ₜ[AL] algebraMap AL HL a
  rw [Algebra.algebraMap_eq_smul_one (A := L), Algebra.algebraMap_eq_smul_one (A := HL),
    TensorProduct.smul_tmul]

private theorem exists_finSub_embedding (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks]
    [IsSepClosed Ks] (L : FinSub F Ks) (F' : Type) [Field F'] [Algebra L.1 F']
    [FiniteDimensional L.1 F'] [Algebra.IsSeparable L.1 F'] :
    ∃ (L' : FinSub F Ks) (h : L ≤ L') (ι : F' →+* L'.1),
      ∀ x : L.1, ι (algebraMap L.1 F' x) = IntermediateField.inclusion h x := by
  haveI := L.2
  let ι : F' →ₐ[L.1] Ks := IsSepClosed.lift
  let E : IntermediateField F Ks := ι.fieldRange.restrictScalars F
  haveI : FiniteDimensional L.1 ι.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι).toLinearEquiv
  haveI : FiniteDimensional F ι.fieldRange := Module.Finite.trans L.1 ι.fieldRange
  have hE : FiniteDimensional F E := ‹FiniteDimensional F ι.fieldRange›
  have hLE : L ≤ ⟨E, hE⟩ := fun x hx ↦ by
    change x ∈ ι.fieldRange
    exact ⟨algebraMap L.1 F' ⟨x, hx⟩, (ι.commutes _).trans rfl⟩
  refine ⟨⟨E, hE⟩, hLE, (ι : F' →+* Ks).codRestrict E.toSubfield.toSubring
    (fun y ↦ ⟨y, rfl⟩), fun x ↦ Subtype.ext ?_⟩
  change ι (algebraMap L.1 F' x) = (x : Ks)
  exact (ι.commutes _).trans rfl

private theorem stage_compat (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks] (C : Type)
    [CommRing C] [Algebra F C] (L L' : FinSub F Ks) (hLL' : L ≤ L') (AL : Type) [CommRing AL]
    [Algebra AL L.1] (F' : Type) [Field F'] [Algebra AL F'] [Algebra L.1 F']
    [IsScalarTower AL L.1 F'] (ι : F' →+* L'.1)
    (hι : ∀ x : L.1, ι (algebraMap L.1 F' x) = IntermediateField.inclusion hLL' x)
    (BF : Type) [CommRing BF] (Φ : C ⊗[F] L.1 ≃+* BF) (y : AL → BF)
    (hΦ : ∀ a, Φ (Algebra.TensorProduct.includeRight (R := F) (A := C) (B := L.1)
      (algebraMap AL L.1 a)) = y a) (a : AL) :
    ((ringDiag F Ks C).map (homOfLE hLL')).hom (Φ.symm (y a)) =
      Algebra.TensorProduct.includeRight (R := F) (A := C) (B := L'.1) (ι (algebraMap AL F' a)) := by
  rw [← hΦ, RingEquiv.symm_apply_apply, IsScalarTower.algebraMap_apply AL L.1 F', hι]
  rfl

private theorem res1_transition_eq_zero (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks]
    (C : Type) [CommRing C] [Algebra F C] (L L' : FinSub F Ks) (hLL' : L ≤ L') (BF : Type)
    [CommRing BF] (Φ : C ⊗[F] L.1 ≃+* BF) (M : Ab.{1}) [Finite M]
    (ξ : H1 (Spec ((ringDiag F Ks C).obj L)) M)
    (h0 : res1 (Spec.map (CommRingCat.ofHom
      (((ringDiag F Ks C).map (homOfLE hLL')).hom.comp Φ.symm.toRingHom))) M
      (res1 (Spec.map (CommRingCat.ofHom Φ.toRingHom)) M ξ) = 0) :
    res1 (Spec.map ((ringDiag F Ks C).map (homOfLE hLL'))) M ξ = 0 := by
  set tr := (ringDiag F Ks C).map (homOfLE hLL')
  have hcomp : Spec.map (CommRingCat.ofHom (tr.hom.comp Φ.symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom Φ.toRingHom) = Spec.map tr := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change tr.hom (Φ.symm (Φ x)) = tr.hom x
    rw [RingEquiv.symm_apply_apply]
  have hres := res1_comp (Spec.map (CommRingCat.ofHom Φ.toRingHom))
    (Spec.map (CommRingCat.ofHom (tr.hom.comp Φ.symm.toRingHom))) M ξ
  rw [hcomp] at hres
  exact hres.trans h0

private theorem stage_kill (A' : Type) [CommRing A'] [IsDomain A'] [IsNoetherianRing A']
    [IsIntegrallyClosed A'] [HenselianLocalRing A'] [IsSepClosed (ResidueField A')]
    (F : Type) [Field F] [Algebra A' F] [IsFractionRing A' F]
    (C : Type) [CommRing C] [Algebra F C] (M : Ab.{1}) [Finite M]
    (hM : IsUnit ((Nat.card M : ℕ) : A')) (L : Type) [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
    ∀ (_ : C ≃ₐ[F] F ⊗[A'] THens A' (maximalIdeal A')),
    ∃ (AL : Type) (_ : CommRing AL) (_ : Algebra AL L) (BF : Type) (_ : CommRing BF)
      (Φ : C ⊗[F] L ≃+* BF) (y : AL → BF),
      (∀ a, Φ (Algebra.TensorProduct.includeRight (R := F) (A := C) (B := L)
        (algebraMap AL L a)) = y a) ∧
      ∀ ξ' : H1 (Spec (.of BF)) M, ∃ (F' : Type) (_ : Field F') (_ : Algebra L F')
        (_ : Algebra AL F') (_ : IsScalarTower AL L F'), FiniteDimensional L F' ∧
        Algebra.IsSeparable L F' ∧
        ∀ (BF' : Type) [CommRing BF'] (ζ : BF →+* BF') (ζ' : F' →+* BF'),
          (∀ a : AL, ζ (y a) = ζ' (algebraMap AL F' a)) →
          res1 (Spec.map (CommRingCat.ofHom ζ)) M ξ' = 0 := by
  classical
  letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
  intro eC
  letI : Algebra A' L := ((algebraMap F L).comp (algebraMap A' F)).toAlgebra
  haveI : IsScalarTower A' F L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hfinAL, hnoethAL, hnormAL, hHAL, hscAL, -, -, -⟩ :=
    normalization_and_tHens_tensor_normal A' F L
  set AL := integralClosure A' L
  haveI := hfinAL
  haveI := hnoethAL
  haveI := hnormAL
  letI := hHAL
  haveI := hscAL
  haveI : IsFractionRing AL L := integralClosure.isFractionRing_of_finite_extension F L
  letI : Algebra AL (THens AL (maximalIdeal AL)) := (tBase AL (maximalIdeal AL)).toAlgebra
  set HL := THens AL (maximalIdeal AL)
  set BF := L ⊗[AL] HL
  letI : Algebra HL BF := Algebra.TensorProduct.rightAlgebra
  haveI : IsScalarTower AL HL BF :=
    Algebra.TensorProduct.right_isScalarTower (R := AL) (A := L) (B := HL)
  haveI hP : Algebra.IsPushout AL HL L BF := (TensorProduct.isPushout (R := AL) (S := L)
    (T := HL)).symm
  haveI : IsLocalization (AL⁰.map (tBase AL (maximalIdeal AL))) BF :=
    (Algebra.isLocalization_iff_isPushout AL⁰ L).mpr hP
  obtain ⟨Φ, hΦ⟩ := exists_stage_equiv A' F C L AL eC
  have hM' : IsUnit ((Nat.card M : ℕ) : AL) := by
    simpa using hM.map (algebraMap A' AL)
  refine ⟨AL, inferInstance, inferInstance, BF, inferInstance, Φ,
    fun a ↦ algebraMap HL BF (tBase AL (maximalIdeal AL) a), hΦ, fun ξ' ↦ ?_⟩
  obtain ⟨F', _, _, _, _, hfd', hsep', hkill⟩ :=
    exists_finite_separable_res1_eq_zero AL L BF M hM' ξ'
  exact ⟨F', inferInstance, inferInstance, inferInstance, inferInstance, hfd', hsep', hkill⟩

/-- $H^1$ classes on $\operatorname{Spec}(C\otimes_FL)$ die in a finite extension -/
theorem _root_.solution (A' : Type) [CommRing A'] [IsDomain A'] [IsNoetherianRing A']
    [IsIntegrallyClosed A'] [HenselianLocalRing A'] [IsSepClosed (ResidueField A')]
    (F : Type) [Field F] [Algebra A' F] [IsFractionRing A' F]
    (Ks : Type) [Field Ks] [Algebra F Ks] [Algebra.IsSeparable F Ks] [IsSepClosed Ks]
    (C : Type) [CommRing C] [Algebra F C] (M : Ab.{1}) [Finite M]
    (hM : IsUnit ((Nat.card M : ℕ) : A')) :
    letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
    ∀ (_ : C ≃ₐ[F] F ⊗[A'] THens A' (maximalIdeal A')) (j : (FinSub F Ks)ᵒᵖ)
      (ξ : H1 ((etaleSystem F Ks C).obj j).left M),
      ∃ (j' : (FinSub F Ks)ᵒᵖ) (a : j' ⟶ j),
        res1 ((etaleSystem F Ks C).map a).left M ξ = 0 := by
  classical
  letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
  intro eC j ξ
  obtain ⟨L⟩ := j
  haveI := L.2
  haveI : Algebra.IsSeparable F L.1 := Algebra.isSeparable_tower_bot_of_isSeparable F L.1 Ks
  obtain ⟨AL, _, _, BF, _, Φ, y, hΦ, hkill⟩ := stage_kill A' F C M hM L.1 eC
  obtain ⟨F', _, _, _, _, hfd', hsep', hkill'⟩ :=
    hkill (res1 (Spec.map (CommRingCat.ofHom Φ.toRingHom)) M ξ)
  obtain ⟨L', hLL', ι, hι⟩ := exists_finSub_embedding F Ks L F'
  refine ⟨Opposite.op L', (homOfLE hLL').op, ?_⟩
  exact res1_transition_eq_zero F Ks C L L' hLL' BF Φ M ξ
    (hkill' _ _ ((Algebra.TensorProduct.includeRight (R := F) (A := C) (B := L'.1)).toRingHom.comp ι)
      (stage_compat F Ks C L L' hLL' AL F' ι hι BF Φ y hΦ))

end WeilConjectures.Etale
end

end
