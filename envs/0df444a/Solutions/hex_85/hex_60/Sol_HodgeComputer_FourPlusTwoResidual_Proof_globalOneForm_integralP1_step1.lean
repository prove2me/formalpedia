-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:30:30.929357+00:00
-- url     : https://prove2.me/submissions/07ad4073-6554-4e4a-839f-d7f94adca232

import Definitions.hex_58.hex_7b.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1BundleStep1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section BuildIntegralP1Step1Proof

private lemma isIntegral_of_algEquiv_integralClosure {K R M S : Type}
    [Field K] [CommRing R] [CommRing M] [CommRing S]
    [Algebra K R] [Algebra K M] [Algebra K S] [Algebra R M] [IsScalarTower K R M]
    (e : S ≃ₐ[K] ↥(integralClosure R M)) :
    letI : Algebra R S := (e.symm.toRingHom.comp (algebraMap R _)).toAlgebra
    Algebra.IsIntegral R S := by
  let _ : Algebra R S := (e.symm.toRingHom.comp (algebraMap R _)).toAlgebra
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpe⟩ := (e x).2
  refine ⟨p, hp, e.injective ?_⟩
  rw [map_zero]; apply Subtype.ext; rw [ZeroMemClass.coe_zero, ← hpe]
  change (e.toRingHom (Polynomial.eval₂ (e.symm.toRingHom.comp (algebraMap R _)) x p)).1 = _
  rw [Polynomial.hom_eval₂]
  have hcomp : e.toRingHom.comp (e.symm.toRingHom.comp (algebraMap R ↥(integralClosure R M))) =
      algebraMap R _ := RingHom.ext fun b => e.apply_symm_apply _
  rw [hcomp]
  change (algebraMap ↥(integralClosure R M) M)
    (Polynomial.eval₂ (algebraMap R ↥(integralClosure R M)) (e.toRingHom x) p) = _
  rw [Polynomial.hom_eval₂]; rfl

private lemma isIntegral_of_algEquiv_p1Inf {K R M S : Type}
    [Field K] [CommRing R] [Field M] [CommRing S]
    [Algebra K R] [Algebra K M] [Algebra K S] [Algebra R[T;T⁻¹] M]
    [IsScalarTower K R[T;T⁻¹] M]
    (e : S ≃ₐ[K] ↥(P1InfSubalg K R M)) (φ : R[X] →ₐ[K] S)
    (hφ : ∀ p, (e (φ p)).1 = invPolyToM K R M p) :
    ∀ b : S, @IsIntegral R[X] S _ _ φ.toRingHom.toAlgebra b := by
  intro b
  let _ : Algebra R[X] M := (invPolyToM K R M).toRingHom.toAlgebra
  obtain ⟨p, hp, hpe⟩ := (e b).2
  refine ⟨p, hp, e.injective ?_⟩
  rw [map_zero]; apply Subtype.ext; rw [ZeroMemClass.coe_zero, ← hpe]
  change (e.toRingHom (Polynomial.eval₂ φ.toRingHom b p)).1 = _
  rw [Polynomial.hom_eval₂]
  have hcomp : ((Subalgebra.val (P1InfSubalg K R M)).toRingHom.comp e.toRingHom).comp φ.toRingHom =
      (invPolyToM K R M).toRingHom := RingHom.ext fun q => hφ q
  change (Subalgebra.val (P1InfSubalg K R M)).toRingHom
    (Polynomial.eval₂ (e.toRingHom.comp φ.toRingHom) (e.toRingHom b) p) = _
  rw [Polynomial.hom_eval₂, ← RingHom.comp_assoc, hcomp]; rfl

private lemma integralP1OverlapEquivL_res_left
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) :
    (integralP1OverlapEquivL hLF ϖ hϖ
      (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (show integralP1J K D M ϖ ⁻¹ᵁ ((integralP1GlueData K D M).U₀ ⊓ (integralP1GlueData K D M).U₁) ≤
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ from fun _ hx => hx.1) x)).1 =
      (integralP1Equiv0L hLF ϖ hϖ x).1 := by
  let G := integralP1GlueData K D M
  let ϖ_X := integralP1VarpiX K D M ϖ
  have hLM := integralP1_hLM (K := K) (D := D) (L := L) (F := F) (M := M) hLF
  have hDL := integralP1_hDL (K := K) (D := D) (L := L) (M := M) hLM
  let inc0L : G.B₀ →ₐ[K] ↥(integralClosure L[X] M) :=
    { toFun := fun y => ⟨y.1, by
        let _ : Algebra D[X] L[X] := (Polynomial.mapRingHom (algebraMap D L)).toAlgebra
        have _ : IsScalarTower D[X] L[X] M := IsScalarTower.of_algebraMap_eq fun p => (hDL p).symm
        exact y.2.tower_top (R := D[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        change (algebraMap K ↥(integralClosure D[X] M) c).1 =
          (algebraMap K ↥(integralClosure L[X] M) c).1
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[X] M]) }
  let inc01L : G.B₀₁ →ₐ[K] ↥(integralClosure L[T;T⁻¹] M) :=
    { toFun := fun y => ⟨y.1, by
        let _ : Algebra D[T;T⁻¹] L[T;T⁻¹] := (FptCech.laurentBaseChangeAlgHom K D L).toRingHom.toAlgebra
        have _ : IsScalarTower D[T;T⁻¹] L[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun b => (hLM b).symm
        exact y.2.tower_top (R := D[T;T⁻¹])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        change (algebraMap K ↥(integralClosure D[T;T⁻¹] M) c).1 =
          (algebraMap K ↥(integralClosure L[T;T⁻¹] M) c).1
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[T;T⁻¹] M]) }
  have hloc0 : @IsLocalization.Away G.B₀ _ (G.secEquiv0 (HodgeComputer.CechDeRham.secRes G.sX le_top ϖ_X))
      ↥(integralClosure L[X] M) _ inc0L.toRingHom.toAlgebra := by
    rw [integralP1VarpiX_secEquiv0 K D M ϖ]
    exact isLoc_icPoly_away (K := K) (D := D) (L := L) (M := M) hDL hϖ
  have hloc01 : @IsLocalization.Away G.B₀₁ _ (G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX le_top ϖ_X))
      ↥(integralClosure L[T;T⁻¹] M) _ inc01L.toRingHom.toAlgebra := by
    rw [integralP1VarpiX_secEquiv01 K D M ϖ]
    exact isLoc_icLaurent_away (K := K) (D := D) (L := L) (M := M) hLM hϖ
  let j0L : ↥(integralClosure L[X] M) →ₐ[K] ↥(integralClosure L[T;T⁻¹] M) :=
    { toFun := fun y => ⟨y.1, y.2.tower_top (R := L[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K L[X] M]) }
  unfold integralP1OverlapEquivL integralP1Equiv0L
  exact congrArg Subtype.val (GlueTwoAffineData.secEquivBasicOpenAway_res
    G.sX ϖ_X inf_le_left G.isAffineOpen_U₀ G.isAffineOpen_U₀_inf_U₁
    G.secEquiv0 G.secEquiv01 G.inc₀ G.secEquiv01_res_left
    inc0L inc01L j0L (fun _ => rfl) hloc0 hloc01 x)

private lemma integralP1OverlapEquivL_res_right
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) :
    (integralP1OverlapEquivL hLF ϖ hϖ
      (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (show integralP1J K D M ϖ ⁻¹ᵁ ((integralP1GlueData K D M).U₀ ⊓ (integralP1GlueData K D M).U₁) ≤
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁ from fun _ hx => hx.2) x)).1 =
      (integralP1Equiv1L hLF ϖ hϖ x).1 := by
  let G := integralP1GlueData K D M
  let ϖ_X := integralP1VarpiX K D M ϖ
  have hLM := integralP1_hLM (K := K) (D := D) (L := L) (F := F) (M := M) hLF
  have hDL_inf := integralP1_hDL_inf (K := K) (D := D) (L := L) (M := M) hLM
  let inc1L : G.B₁ →ₐ[K] ↥(P1InfSubalg K L M) :=
    { toFun := fun y => ⟨y.1, by
        let _ : Algebra D[X] L[X] := (Polynomial.mapRingHom (algebraMap D L)).toAlgebra
        let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
        let _ : Algebra L[X] M := (invPolyToM K L M).toRingHom.toAlgebra
        have _ : IsScalarTower D[X] L[X] M := IsScalarTower.of_algebraMap_eq fun p => (hDL_inf p).symm
        exact y.2.tower_top (R := D[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let inc01L : G.B₀₁ →ₐ[K] ↥(integralClosure L[T;T⁻¹] M) :=
    { toFun := fun y => ⟨y.1, by
        let _ : Algebra D[T;T⁻¹] L[T;T⁻¹] := (FptCech.laurentBaseChangeAlgHom K D L).toRingHom.toAlgebra
        have _ : IsScalarTower D[T;T⁻¹] L[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun b => (hLM b).symm
        exact y.2.tower_top (R := D[T;T⁻¹])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        change (algebraMap K ↥(integralClosure D[T;T⁻¹] M) c).1 =
          (algebraMap K ↥(integralClosure L[T;T⁻¹] M) c).1
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[T;T⁻¹] M]) }
  have hloc1 : @IsLocalization.Away G.B₁ _ (G.secEquiv1 (HodgeComputer.CechDeRham.secRes G.sX le_top ϖ_X))
      ↥(P1InfSubalg K L M) _ inc1L.toRingHom.toAlgebra := by
    rw [integralP1VarpiX_secEquiv1 K D M ϖ]
    exact isLoc_icInf_away (K := K) (D := D) (L := L) (M := M) hLM hϖ
  have hloc01 : @IsLocalization.Away G.B₀₁ _ (G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX le_top ϖ_X))
      ↥(integralClosure L[T;T⁻¹] M) _ inc01L.toRingHom.toAlgebra := by
    rw [integralP1VarpiX_secEquiv01 K D M ϖ]
    exact isLoc_icLaurent_away (K := K) (D := D) (L := L) (M := M) hLM hϖ
  let j1L : ↥(P1InfSubalg K L M) →ₐ[K] ↥(integralClosure L[T;T⁻¹] M) :=
    { toFun := fun y => ⟨y.1, by
        let _ : Algebra L[X] L[T;T⁻¹] := (FptCech.toLaurentInvAlgHom K L).toRingHom.toAlgebra
        let _ : Algebra L[X] M := (invPolyToM K L M).toRingHom.toAlgebra
        have _ : IsScalarTower L[X] L[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun _ => rfl
        exact y.2.tower_top (R := L[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K L[T;T⁻¹] M]) }
  unfold integralP1OverlapEquivL integralP1Equiv1L
  exact congrArg Subtype.val (GlueTwoAffineData.secEquivBasicOpenAway_res
    G.sX ϖ_X inf_le_right G.isAffineOpen_U₁ G.isAffineOpen_U₀_inf_U₁
    G.secEquiv1 G.secEquiv01 G.inc₁ G.secEquiv01_res_right
    inc1L inc01L j1L (fun _ => rfl) hloc1 hloc01 x)

private theorem exists_dvr_oneForm_of_integralP1_regular_step
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing L[X] F] [IsFractionRing L[T;T⁻¹] F]
    [FiniteDimensional F M]
    [Algebra.FormallyEtale D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    [Algebra L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower K L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [Algebra L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [IsScalarTower K L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [IsScalarTower L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [Algebra.IsIntegral L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [(((integralP1GlueData K D M).scheme.basicOpen (integralP1VarpiX K D M ϖ)).toScheme).IsSeparated]
    (h01L_eq : ∀ x, algebraMap (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M x =
      (integralP1OverlapEquivL hLF ϖ hϖ x).1)
    (h01L_res_left :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp
        (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX) inf_le_left) =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M)
    (φinfL : L[X] →ₐ[K] HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))
    (hintInfL : ∀ b : HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁),
      @IsIntegral L[X] _ _ _ φinfL.toRingHom.toAlgebra b)
    (h01L_res_right :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp
        (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX) inf_le_right) =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M)
    (hφinfL :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp φinfL =
      (IsScalarTower.toAlgHom K L[T;T⁻¹] M).comp (FptCech.toLaurentInvAlgHom K L))
    {m : ℕ} (W : Fin m → (integralP1GlueData K D M).scheme.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : HodgeComputer.CechDeRham.cechObj (integralP1GlueData K D M).sX W 2 1)
    (hc : HodgeComputer.CechDeRham.cechDiff (integralP1GlueData K D M).sX W 2 1 c = 0)
    (hU₀L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))
    (hU₁L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))
    (hWcovL : ⨆ i : Fin m, integralP1J K D M ϖ ⁻¹ᵁ W i = ⊤)
    (hcL : HodgeComputer.CechDeRham.cechDiff (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) 2 1
      (FptCech.cechPullback (f := integralP1J K D M ϖ)
        (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sX := (integralP1GlueData K D M).sX)
        (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W) rfl (fun _ => le_refl _) 2 1 c) = 0) :
    ∃ ηD : KaehlerDifferential K D,
      (⟨ExteriorAlgebra.ι L (KaehlerDifferential.map K K D L ηD), by
          change _ ∈ (LinearMap.range (ExteriorAlgebra.ι L)) ^ 1
          rw [pow_one]; exact LinearMap.mem_range_self _ _⟩ : HodgeComputer.CechDeRham.deRhamModule K L 1) =
        FptCech.twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
          (FptCech.baseChangeKaehlerBasis bD) (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
          hU₀L hU₁L
          (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i)
          (fun i => (hWaff i).ι_basicOpen_preimage (integralP1VarpiX K D M ϖ)) hWcovL
          (FptCech.cechPullback (f := integralP1J K D M ϖ)
            (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
            (sX := (integralP1GlueData K D M).sX)
            (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W) rfl (fun _ => le_refl _) 2 1 c) hcL := by
  let G := integralP1GlueData K D M
  let ϖ_X := integralP1VarpiX K D M ϖ
  let j := integralP1J K D M ϖ
  let _ : Algebra D[T;T⁻¹] (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁)) :=
    (G.secEquiv01.symm.toRingHom.comp (algebraMap D[T;T⁻¹] G.B₀₁)).toAlgebra
  let _ : Algebra (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁)) M :=
    ((algebraMap G.B₀₁ M).comp G.secEquiv01.toRingHom).toAlgebra
  have _ : IsScalarTower K D[T;T⁻¹] (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K _ x = G.secEquiv01.symm (algebraMap D[T;T⁻¹] G.B₀₁ (algebraMap K D[T;T⁻¹] x))
      rw [← IsScalarTower.algebraMap_apply K D[T;T⁻¹] G.B₀₁, G.secEquiv01.symm.commutes]
  have _ : IsScalarTower K (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁)) M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K M x = (G.secEquiv01 (algebraMap K _ x)).1
      rw [G.secEquiv01.commutes]; exact IsScalarTower.algebraMap_apply K G.B₀₁ M x
  have _ : IsScalarTower D[T;T⁻¹] (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁)) M :=
    IsScalarTower.of_algebraMap_eq fun b => by
      change algebraMap D[T;T⁻¹] M b = (G.secEquiv01 (G.secEquiv01.symm (algebraMap D[T;T⁻¹] G.B₀₁ b))).1
      rw [G.secEquiv01.apply_symm_apply]; rfl
  have _ : Algebra.IsIntegral D[T;T⁻¹] (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁)) :=
    isIntegral_of_algEquiv_integralClosure G.secEquiv01
  let _ : Algebra D[X] (HodgeComputer.CechDeRham.Sec G.sX G.U₀) :=
    (G.secEquiv0.symm.toRingHom.comp (algebraMap D[X] G.B₀)).toAlgebra
  let _ : Algebra (HodgeComputer.CechDeRham.Sec G.sX G.U₀) M :=
    ((algebraMap G.B₀ M).comp G.secEquiv0.toRingHom).toAlgebra
  have _ : IsScalarTower K D[X] (HodgeComputer.CechDeRham.Sec G.sX G.U₀) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K _ x = G.secEquiv0.symm (algebraMap D[X] G.B₀ (algebraMap K D[X] x))
      rw [← IsScalarTower.algebraMap_apply K D[X] G.B₀, G.secEquiv0.symm.commutes]
  have _ : IsScalarTower K (HodgeComputer.CechDeRham.Sec G.sX G.U₀) M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K M x = (G.secEquiv0 (algebraMap K _ x)).1
      rw [G.secEquiv0.commutes]; exact IsScalarTower.algebraMap_apply K G.B₀ M x
  have _ : IsScalarTower D[X] (HodgeComputer.CechDeRham.Sec G.sX G.U₀) M :=
    IsScalarTower.of_algebraMap_eq fun p => by
      change algebraMap D[X] M p = (G.secEquiv0 (G.secEquiv0.symm (algebraMap D[X] G.B₀ p))).1
      rw [G.secEquiv0.apply_symm_apply]; rfl
  have _ : Algebra.IsIntegral D[X] (HodgeComputer.CechDeRham.Sec G.sX G.U₀) :=
    isIntegral_of_algEquiv_integralClosure G.secEquiv0
  let _ : Algebra (HodgeComputer.CechDeRham.Sec G.sX G.U₁) M :=
    ((Subalgebra.val (P1InfSubalg K D M)).toRingHom.comp G.secEquiv1.toRingHom).toAlgebra
  have _ : IsScalarTower K (HodgeComputer.CechDeRham.Sec G.sX G.U₁) M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K M x = (G.secEquiv1 (algebraMap K _ x)).1
      rw [G.secEquiv1.commutes]; rfl
  let φinf : D[X] →ₐ[K] HodgeComputer.CechDeRham.Sec G.sX G.U₁ :=
    G.secEquiv1.symm.toAlgHom.comp
      { toFun := fun p => ⟨invPolyToM K D M p, by
          let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
          change IsIntegral D[X] (algebraMap D[X] M p)
          exact isIntegral_algebraMap⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _),
        commutes' := fun x => Subtype.ext ((invPolyToM K D M).commutes x) }
  have hφinf : ∀ p, (G.secEquiv1 (φinf p)).1 = invPolyToM K D M p := fun p => by
    dsimp only [φinf]; rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, G.secEquiv1.apply_symm_apply]; rfl
  have hintInf : ∀ b : HodgeComputer.CechDeRham.Sec G.sX G.U₁, @IsIntegral D[X] (HodgeComputer.CechDeRham.Sec G.sX G.U₁) _ _ φinf.toRingHom.toAlgebra b :=
    isIntegral_of_algEquiv_p1Inf G.secEquiv1 φinf hφinf
  have hpull_01 :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁)) M).comp
        (HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ G.sX) (sY := G.sX) rfl (le_refl _)) =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁)) M := by
    apply AlgHom.ext; intro x
    change algebraMap _ M _ = (G.secEquiv01 x).1
    rw [h01L_eq]
    exact integralP1OverlapEquivL_pullback hLF ϖ hϖ x
  have hreg := FptCech.regular_residue_of_finite_P1_cover (K := K) (D := D) (L := L) (F := F) (M := M)
    hLF bD G.sX (j ≫ G.sX) (j := j) rfl G.isAffineOpen_U₀ G.isAffineOpen_U₁
    hU₀L hU₁L
    (AlgHom.ext fun x => congrArg Subtype.val (G.secEquiv01_res_left x))
    φinf hintInf
    (AlgHom.ext fun x => congrArg Subtype.val (G.secEquiv01_res_right x))
    (AlgHom.ext hφinf)
    h01L_res_left
    φinfL hintInfL
    h01L_res_right
    hφinfL
    hpull_01
    W hWaff (fun i => (hWaff i).ι_basicOpen_preimage ϖ_X) hWcov c hc
  let ωD := Classical.choose (FptCech.trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M)
    bD (HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁))
    (Classical.choice (FptCech.exists_twoOpen_overlap_form G.sX G.isAffineOpen_U₀ G.isAffineOpen_U₁
      W hWaff hWcov 2 c hc)).θ₀inf)
  let cD : D := -((FptCech.laurentTwoFormEquiv bD ωD).coeff (-1))
  refine ⟨cD • bD 0, ?_⟩
  have hmemD : ExteriorAlgebra.ι D (cD • bD 0) ∈ (LinearMap.range (ExteriorAlgebra.ι D)) ^ 1 := by
    rw [pow_one]; exact LinearMap.mem_range_self _ _
  have hmemL : ExteriorAlgebra.ι L (KaehlerDifferential.map K K D L (cD • bD 0)) ∈
      (LinearMap.range (ExteriorAlgebra.ι L)) ^ 1 := by
    rw [pow_one]; exact LinearMap.mem_range_self _ _
  have hη_eq : FptCech.twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M)
      bD G.sX G.isAffineOpen_U₀ G.isAffineOpen_U₁ W hWaff hWcov c hc =
      ⟨ExteriorAlgebra.ι D (cD • bD 0), hmemD⟩ := by
    apply Subtype.ext
    change (FptCech.laurentRes bD ωD).1 = ExteriorAlgebra.ι D (cD • bD 0)
    rw [map_smul]
    simp only [FptCech.laurentRes, LinearMap.coe_mk, AddHom.coe_mk, cD, Submodule.coe_neg,
      SetLike.val_smul, neg_smul]
  have hmap_eq : HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K D L) 1
      (⟨ExteriorAlgebra.ι D (cD • bD 0), hmemD⟩ : HodgeComputer.CechDeRham.deRhamModule K D 1) =
      ⟨ExteriorAlgebra.ι L (KaehlerDifferential.map K K D L (cD • bD 0)), hmemL⟩ := by
    apply Subtype.ext
    rw [HodgeComputer.CechDeRham.deRhamMap_coe, HodgeComputer.CechDeRham.deRhamAlgMap_ι, kaehlerMap_toAlgHom_eq]
  rw [← hmap_eq, ← hη_eq, hreg.2.2]

private theorem integralP1Step1Bundle_proof : IntegralP1Step1Bundle where
  integralP1OverlapEquivL_res_left := @integralP1OverlapEquivL_res_left
  integralP1OverlapEquivL_res_right := @integralP1OverlapEquivL_res_right
  exists_dvr_oneForm_of_integralP1_regular_step := @exists_dvr_oneForm_of_integralP1_regular_step

end BuildIntegralP1Step1Proof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.IntegralP1Step1Bundle :=
  FptGlobalOneForm.integralP1Step1Bundle_proof
