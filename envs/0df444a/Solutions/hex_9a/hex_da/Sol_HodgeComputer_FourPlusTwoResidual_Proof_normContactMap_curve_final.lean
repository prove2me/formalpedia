-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_curve_final
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:12:55.292572+00:00
-- url     : https://prove2.me/submissions/b4debfa6-6752-4a10-9efc-237784c26748

import Definitions.hex_88.hex_08.Def_HodgeComputerFPT_NormContactMap_Curve

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

section CurveFinalProof

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
open scoped TensorProduct

private theorem overlapEquiv_symm_tOInf_pow (k : ℕ) :
    overlapEquiv.symm (algebraMap OInfRing OInfAwayT (tOInf ^ k)) =
      IsLocalization.mk' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0) := by
  apply overlapEquiv.injective
  rw [overlapEquiv.apply_symm_apply]
  apply oInfAwayTToLGammaInf_injective
  change oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (tOInf ^ k)) =
    oInfAwayTToLGammaInf (overlapHom (IsLocalization.mk' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0)))
  rw [oInfAwayTToLGammaInf_overlapHom, oInfAwayTToLGammaInf_algebraMap, map_pow, algebraMap_tOInf]
  have hne : (lGammaEquivInf tParamL) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  have hmk := congrArg o0AwayTToLGamma
    (IsLocalization.mk'_spec' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0))
  rw [map_mul, o0AwayTToLGamma_algebraMap, o0AwayTToLGamma_algebraMap, map_one] at hmk
  change algebraMap O0Ring LGamma (tO0 ^ k) *
      o0AwayTToLGamma (IsLocalization.mk' O0AwayT 1 (⟨tO0 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tO0)) = 1 at hmk
  rw [map_pow, algebraMap_tO0] at hmk
  rw [← map_pow, ← map_mul, hmk, map_one, map_pow, ← mul_pow, ← map_mul, mul_inv_cancel₀ tParamL_ne_zero,
    map_one, one_pow]

private theorem overlapEquiv_tO0_pow (k : ℕ) :
    overlapEquiv (algebraMap O0Ring O0AwayT (tO0 ^ k)) =
      IsLocalization.mk' OInfAwayT 1 (⟨tOInf ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tOInf) := by
  apply oInfAwayTToLGammaInf_injective
  change oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (tO0 ^ k))) = _
  rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap, map_pow, algebraMap_tO0]
  have hne : (lGammaEquivInf tParamL⁻¹) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  have hmk := congrArg oInfAwayTToLGammaInf
    (IsLocalization.mk'_spec' OInfAwayT 1 (⟨tOInf ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tOInf))
  rw [map_mul, oInfAwayTToLGammaInf_algebraMap, oInfAwayTToLGammaInf_algebraMap, map_one] at hmk
  change algebraMap OInfRing LGammaInf (tOInf ^ k) *
      oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT 1 (⟨tOInf ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers tOInf)) = 1 at hmk
  rw [map_pow, algebraMap_tOInf] at hmk
  rw [hmk, map_pow, ← mul_pow, ← map_mul, inv_mul_cancel₀ tParamL_ne_zero, map_one, one_pow]

private theorem curveGlueData_ι_comp_sC_false :
    curveGlueData.ι false ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
  curveOpenCover.ι_glueMorphisms _ _ false

private theorem curveGlueData_ι_comp_sC_true :
    curveGlueData.ι true ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K OInfRing)) :=
  curveOpenCover.ι_glueMorphisms _ _ true

open TensorProduct in
private theorem isClosedImmersion_diag_pullback (i j : Bool) :
    IsClosedImmersion
      ((Limits.pullbackDiagonalMapIdIso (curveGlueData.ι i) (curveGlueData.ι j) sC).inv ≫
        Limits.pullback.snd (Limits.pullback.diagonal sC)
          (Limits.pullback.map (curveGlueData.ι i ≫ sC) (curveGlueData.ι j ≫ sC) sC sC
            (curveGlueData.ι i) (curveGlueData.ι j) (𝟙 SpecK) (Category.comp_id _)
            (Category.comp_id _))) := by
  let e₂ : Limits.pullback (curveGlueData.ι i) (curveGlueData.ι j) ≅ curveGlueData.V (i, j) :=
    Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) (curveGlueData.vPullbackConeIsLimit i j)
  have he₂_fst : e₂.inv ≫ Limits.pullback.fst (curveGlueData.ι i) (curveGlueData.ι j) = curveGlueData.f i j :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.left
  have he₂_snd : e₂.inv ≫ Limits.pullback.snd (curveGlueData.ι i) (curveGlueData.ι j) =
      curveGlueData.t i j ≫ curveGlueData.f j i :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.right
  cases i <;> cases j
  · -- Case `(false, false)`: `O0Ring ⊗_K O0Ring → O0Ring`
    let e₁ : Limits.pullback (curveGlueData.ι false ≫ sC) (curveGlueData.ι false ≫ sC) ≅
        Spec (CommRingCat.of (O0Ring ⊗[K] O0Ring)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_false curveGlueData_ι_comp_sC_false ≪≫
        pullbackSpecIso K O0Ring O0Ring
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : O0Ring ⊗[K] O0Ring →+* O0Ring :=
      (Algebra.TensorProduct.lift (AlgHom.id K O0Ring) (AlgHom.id K O0Ring) (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := fun a => ⟨a ⊗ₜ 1, by simp [F]⟩
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := O0Ring ⊗[K] O0Ring) (S := O0Ring) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K O0Ring O0Ring).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change 𝟙 (Spec (CommRingCat.of O0Ring)) = Spec.map _
      rw [← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 (Spec (CommRingCat.of O0Ring)) ≫ 𝟙 _ = Spec.map _
      rw [Category.comp_id, ← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
  · -- Case `(false, true)`: `O0Ring ⊗_K OInfRing → O0AwayT`
    let e₁ : Limits.pullback (curveGlueData.ι false ≫ sC) (curveGlueData.ι true ≫ sC) ≅
        Spec (CommRingCat.of (O0Ring ⊗[K] OInfRing)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_false curveGlueData_ι_comp_sC_true ≪≫
        pullbackSpecIso K O0Ring OInfRing
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let fL : O0Ring →ₐ[K] O0AwayT := IsScalarTower.toAlgHom K O0Ring O0AwayT
    let fR : OInfRing →ₐ[K] O0AwayT := overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)
    let F : O0Ring ⊗[K] OInfRing →+* O0AwayT :=
      (Algebra.TensorProduct.lift fL fR (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := by
      intro z
      obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) z
      refine ⟨a ⊗ₜ (tOInf ^ k), ?_⟩
      change algebraMap O0Ring O0AwayT a * overlapEquiv.symm (algebraMap OInfRing OInfAwayT (tOInf ^ k)) = _
      rw [overlapEquiv_symm_tOInf_pow k]
      have h1 : algebraMap O0Ring O0AwayT a = IsLocalization.mk' O0AwayT a (1 : Submonoid.powers tO0) :=
        (IsLocalization.mk'_one O0AwayT a).symm
      rw [h1, ← IsLocalization.mk'_mul, mul_one, one_mul]
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := O0Ring ⊗[K] OInfRing) (S := O0AwayT) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K O0Ring OInfRing).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) = Spec.map _
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fL]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) = Spec.map _
      rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fR, overlapAlgEquiv]; rfl
  · -- Case `(true, false)`: `OInfRing ⊗_K O0Ring → OInfAwayT`
    let e₁ : Limits.pullback (curveGlueData.ι true ≫ sC) (curveGlueData.ι false ≫ sC) ≅
        Spec (CommRingCat.of (OInfRing ⊗[K] O0Ring)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_true curveGlueData_ι_comp_sC_false ≪≫
        pullbackSpecIso K OInfRing O0Ring
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let fL : OInfRing →ₐ[K] OInfAwayT := IsScalarTower.toAlgHom K OInfRing OInfAwayT
    let fR : O0Ring →ₐ[K] OInfAwayT := overlapAlgEquiv.toAlgHom.comp (IsScalarTower.toAlgHom K O0Ring O0AwayT)
    let F : OInfRing ⊗[K] O0Ring →+* OInfAwayT :=
      (Algebra.TensorProduct.lift fL fR (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := by
      intro w
      obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) w
      refine ⟨b ⊗ₜ (tO0 ^ k), ?_⟩
      change algebraMap OInfRing OInfAwayT b * overlapEquiv (algebraMap O0Ring O0AwayT (tO0 ^ k)) = _
      rw [overlapEquiv_tO0_pow k]
      have h1 : algebraMap OInfRing OInfAwayT b = IsLocalization.mk' OInfAwayT b (1 : Submonoid.powers tOInf) :=
        (IsLocalization.mk'_one OInfAwayT b).symm
      rw [h1, ← IsLocalization.mk'_mul, mul_one, one_mul]
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := OInfRing ⊗[K] O0Ring) (S := OInfAwayT) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K OInfRing O0Ring).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) = Spec.map _
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fL]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change Spec.map (CommRingCat.ofHom overlapEquiv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) = Spec.map _
      rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      simp [F, fR, overlapAlgEquiv]
  · -- Case `(true, true)`: `OInfRing ⊗_K OInfRing → OInfRing`
    let e₁ : Limits.pullback (curveGlueData.ι true ≫ sC) (curveGlueData.ι true ≫ sC) ≅
        Spec (CommRingCat.of (OInfRing ⊗[K] OInfRing)) :=
      Limits.pullback.congrHom curveGlueData_ι_comp_sC_true curveGlueData_ι_comp_sC_true ≪≫
        pullbackSpecIso K OInfRing OInfRing
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
      ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
    let F : OInfRing ⊗[K] OInfRing →+* OInfRing :=
      (Algebra.TensorProduct.lift (AlgHom.id K OInfRing) (AlgHom.id K OInfRing) (fun _ _ => .all _ _)).toRingHom
    have hsurj : Function.Surjective F := fun b => ⟨b ⊗ₜ 1, by simp [F]⟩
    have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := OInfRing ⊗[K] OInfRing) (S := OInfRing) F)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    convert hspec using 1
    rw [← cancel_mono (pullbackSpecIso K OInfRing OInfRing).inv]
    apply Limits.pullback.hom_ext
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_fst, e₁,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_fst, he₂_fst]
      change 𝟙 (Spec (CommRingCat.of OInfRing)) = Spec.map _
      rw [← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]
    · simp only [Iso.trans_hom, Limits.pullback.congrHom_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Limits.pullback.lift_snd, e₁,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [Limits.pullbackDiagonalMapIdIso_inv_snd_snd, he₂_snd]
      change 𝟙 (Spec (CommRingCat.of OInfRing)) ≫ 𝟙 _ = Spec.map _
      rw [Category.comp_id, ← Spec.map_id]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp [F]

/-- `sC : curveC ⟶ Spec K` is separated (proved on the 4 affine opens of `V_i ×_K V_j`). -/
instance isSeparated_sC : IsSeparated sC := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight
    curveOpenCover curveOpenCover sC sC) ?_⟩
  intro ⟨i, j⟩
  dsimp [Scheme, Scheme.Cover.pullbackHom]
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (Limits.pullbackDiagonalMapIdIso ..).inv) _).mp ?_
  exact isClosedImmersion_diag_pullback i j

instance : curveC.IsSeparated := ⟨by
  have : IsSeparated (sC ≫ Limits.terminal.from SpecK) := inferInstance
  rwa [Subsingleton.elim (sC ≫ Limits.terminal.from SpecK) (Limits.terminal.from curveC)] at this⟩

/-- Elementary algebraic lemma: `K[t] ∩ K[t⁻¹] = K` inside `K(t)`. -/
private theorem poly_eq_C_of_ktInvHom_eq (p q : Polynomial K)
    (hpq : ktInvHom (algebraMap (Polynomial K) KtField p) = algebraMap (Polynomial K) KtField q) :
    p = Polynomial.C (p.coeff 0) := by
  by_cases hdeg0 : p.natDegree = 0
  · exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  · exfalso
    have hpne : p ≠ 0 := fun h0 => hdeg0 (by rw [h0, Polynomial.natDegree_zero])
    let N := p.natDegree
    have hNpos : 0 < N := Nat.pos_of_ne_zero hdeg0
    let rev : Polynomial K := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (N - i) (p.coeff i)
    have hL : polyKToLGamma (Polynomial.X ^ N * q) = polyKToLGamma rev := by
      have h1 : tParamL ^ N * lGammaEquivInf.symm (polyKInfToLGammaInf p) = polyKToLGamma rev := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
        simp only [rev, map_sum, Polynomial.aeval_monomial, map_mul, map_pow, polyKInfToLGammaInf,
          polyKToLGamma, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hinv : tParamL ^ N * (tParamL⁻¹) ^ i = tParamL ^ (N - i) := by
          rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero i tParamL_ne_zero),
            ← pow_add, Nat.sub_add_cancel hiN]
        change tParamL ^ N * (algebraMap K LGamma (p.coeff i) * (tParamL⁻¹) ^ i) =
          algebraMap K LGamma (p.coeff i) * tParamL ^ (N - i)
        rw [← hinv]; ring
      have h2 : polyKToLGamma q = lGammaEquivInf.symm (polyKInfToLGammaInf p) := by
        have h := congrArg (fun u => lGammaEquivInf (ktToLGamma u)) hpq
        rw [ktToLGamma_comp_ktInvHom] at h
        have hq' : ktToLGamma (algebraMap (Polynomial K) KtField q) = polyKToLGamma q :=
          ktToLGamma_algebraMap_poly q
        have hp' : ktToLGammaInf (algebraMap (Polynomial K) KtField p) = polyKInfToLGammaInf p :=
          IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p
        rw [hp', hq'] at h
        apply lGammaEquivInf.injective
        rw [lGammaEquivInf.apply_symm_apply]
        exact h.symm
      rw [map_mul, map_pow, show polyKToLGamma Polynomial.X = tParamL from Polynomial.aeval_X _, h2, h1]
    have hpoly : Polynomial.X ^ N * q = rev := tParamL_transcendental hL
    have hc0 := congrArg (fun f : Polynomial K => f.coeff 0) hpoly
    have hLHS : (Polynomial.X ^ N * q).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr hNpos]
    have hRHS : rev.coeff 0 = p.coeff N := by
      have h1 : (Polynomial.lcoeff K 0) rev =
          ∑ i ∈ Finset.range (N + 1), (Polynomial.lcoeff K 0) (Polynomial.monomial (N - i) (p.coeff i)) :=
        map_sum _ _ _
      rw [Polynomial.lcoeff_apply] at h1
      rw [h1, Finset.sum_eq_single N]
      · simp [Polynomial.lcoeff_apply]
      · intro i hi hne
        have hiN : i < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
        have hpos : N - i ≠ 0 := by omega
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hpos]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))).elim
    rw [hLHS, hRHS] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hpne hc0.symm

/-- Every global regular function on `curveC` (an element in `O0Ring ∩ OInfRing ⊂ L_Γ`) is
algebraic over `K`! Zero properness/cohomology needed! -/
theorem globalFunc_isAlgebraic_over_K (x : O0Ring) (y : OInfRing)
    (hxy : lGammaEquivInf (algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y) :
    IsAlgebraic K (algebraMap O0Ring LGamma x) := by
  let α : LGamma := algebraMap O0Ring LGamma x
  have hα0 : IsIntegral (Polynomial K) α := x.2
  have hαInf : IsIntegral (Polynomial K) (lGammaEquivInf α) := by rw [hxy]; exact y.2
  let P0 : Polynomial (Polynomial K) := minpoly (Polynomial K) α
  let PInf : Polynomial (Polynomial K) := minpoly (Polynomial K) (lGammaEquivInf α)
  have hm0 : minpoly KtField α = P0.map (algebraMap (Polynomial K) KtField) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' KtField hα0
  have hmInf : minpoly KtField (lGammaEquivInf α) = PInf.map (algebraMap (Polynomial K) KtField) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' KtField hαInf
  have haeval_map : ∀ (f : Polynomial KtField),
      Polynomial.aeval (lGammaEquivInf α) (f.map ktInvHom) = lGammaEquivInf (Polynomial.aeval α f) := by
    intro f
    induction f using Polynomial.induction_on with
    | C c =>
      simp only [Polynomial.map_C, Polynomial.aeval_C]
      change ktToLGammaInf (ktInvHom c) = lGammaEquivInf (ktToLGamma c)
      rw [← ktToLGamma_comp_ktInvHom, ktInvHom_involutive]
    | add u v hu hv => simp only [Polynomial.map_add, map_add, hu, hv]
    | monomial n c _ =>
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1
      change ktToLGammaInf (ktInvHom c) = lGammaEquivInf (ktToLGamma c)
      rw [← ktToLGamma_comp_ktInvHom, ktInvHom_involutive]
  have hdvd1 : minpoly KtField (lGammaEquivInf α) ∣ (minpoly KtField α).map ktInvHom := by
    apply minpoly.dvd KtField (lGammaEquivInf α)
    rw [haeval_map, minpoly.aeval, map_zero]
  have hdvd2 : (minpoly KtField α).map ktInvHom ∣ minpoly KtField (lGammaEquivInf α) := by
    have h1 : minpoly KtField α ∣ (minpoly KtField (lGammaEquivInf α)).map ktInvHom := by
      apply minpoly.dvd KtField α
      apply lGammaEquivInf.injective
      rw [map_zero, ← haeval_map, Polynomial.map_map]
      have hcomp : ktInvHom.comp ktInvHom = RingHom.id KtField := by
        apply RingHom.ext; exact ktInvHom_involutive
      rw [hcomp, Polynomial.map_id, minpoly.aeval]
    obtain ⟨q, hq⟩ := h1
    refine ⟨q.map ktInvHom, ?_⟩
    have h2 := congrArg (Polynomial.map ktInvHom) hq
    rw [Polynomial.map_mul, Polynomial.map_map] at h2
    have hcomp : ktInvHom.comp ktInvHom = RingHom.id KtField := by
      apply RingHom.ext; exact ktInvHom_involutive
    rw [hcomp, Polynomial.map_id] at h2
    exact h2
  have hα0_kt : IsIntegral KtField α := IsIntegral.tower_top hα0
  have hαInf_kt : IsIntegral KtField (lGammaEquivInf α) := IsIntegral.tower_top hαInf
  have hmon1 : (minpoly KtField (lGammaEquivInf α)).Monic := minpoly.monic hαInf_kt
  have hmon2 : ((minpoly KtField α).map ktInvHom).Monic := (minpoly.monic hα0_kt).map ktInvHom
  have heq_min : (minpoly KtField α).map ktInvHom = minpoly KtField (lGammaEquivInf α) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd1
      (Polynomial.natDegree_le_of_dvd hdvd2 hmon1.ne_zero)
  have hcoeff_C : ∀ i : ℕ, P0.coeff i = Polynomial.C ((P0.coeff i).coeff 0) := by
    intro i
    have hi := congrArg (fun f : Polynomial KtField => f.coeff i) heq_min
    rw [hm0, hmInf, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map] at hi
    exact poly_eq_C_of_ktInvHom_eq (P0.coeff i) (PInf.coeff i) hi
  let Q : Polynomial K :=
    ∑ i ∈ Finset.range (P0.natDegree + 1), Polynomial.monomial i ((P0.coeff i).coeff 0)
  have hQmap : Q.map (algebraMap K (Polynomial K)) = P0 := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_map]
    have hQcoeff : Q.coeff i = if i < P0.natDegree + 1 then (P0.coeff i).coeff 0 else 0 := by
      have h1 : (Polynomial.lcoeff K i) Q =
          ∑ j ∈ Finset.range (P0.natDegree + 1), (Polynomial.lcoeff K i) (Polynomial.monomial j ((P0.coeff j).coeff 0)) :=
        map_sum _ _ _
      rw [Polynomial.lcoeff_apply] at h1
      rw [h1]
      by_cases hi : i < P0.natDegree + 1
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [Polynomial.lcoeff_apply]
        · intro j _ hji; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hi)).elim
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero; intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_range.mp hj)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]
    rw [hQcoeff]
    by_cases hi : i < P0.natDegree + 1
    · simp only [hi, ↓reduceIte]
      exact (hcoeff_C i).symm
    · simp only [hi, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hQne : Q ≠ 0 := by
    intro h0
    have hP00 : P0 = 0 := by rw [← hQmap, h0, Polynomial.map_zero]
    exact (minpoly.monic hα0).ne_zero hP00
  refine ⟨Q, hQne, ?_⟩
  have h1 : Polynomial.aeval α Q = Polynomial.aeval α (Q.map (algebraMap K (Polynomial K))) := by
    rw [Polynomial.aeval_map_algebraMap]
  rw [h1, hQmap]
  exact minpoly.aeval (Polynomial K) α

theorem exists_r_FZ_mem_ideal_R1 :
    ∃ (r : R1) (A B : MvPolynomial (Fin 4) R1),
      r ≠ 0 ∧
      MvPolynomial.C r * MvPolynomial.map (algebraMap K R1) F_Z = A * Q2_R1 + B * h_R1 := by
  classical
  have hmem := F_Z_mem_ideal_L
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨AL, BL, hAB⟩ := hmem
  -- Express each coefficient of `AL` and `BL` in `Frac(O0Ring) = LGamma` and clear denominators in `O0Ring`:
  have hfrac : ∀ x : LGamma, ∃ (n d : O0Ring), d ≠ 0 ∧
      algebraMap O0Ring LGamma d * x = algebraMap O0Ring LGamma n := by
    intro x
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O0Ring) x
    exact ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, IsLocalization.mk'_spec' LGamma n d⟩
  let S := AL.support ∪ BL.support
  choose nA dA hdA hEqA using fun m : S => hfrac (AL.coeff m.1)
  choose nB dB hdB hEqB using fun m : S => hfrac (BL.coeff m.1)
  let dAll : O0Ring := (∏ m : S, dA m) * (∏ m : S, dB m)
  have hdAll_ne : dAll ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => hdA m)
      (Finset.prod_ne_zero_iff.mpr fun m _ => hdB m)
  let r : R1 := algebraMap O0Ring R1 dAll
  have hr_ne : r ≠ 0 := fun h0 => hdAll_ne (by
    have hL : algebraMap O0Ring LGamma dAll = 0 := by
      rw [← r1ToLGamma_algebraMap dAll, show algebraMap O0Ring R1 dAll = 0 from h0, map_zero]
    exact o0_algebraMap_injective (hL.trans (map_zero _).symm))
  let AR1 : MvPolynomial (Fin 4) R1 :=
    ∑ m : S, MvPolynomial.monomial m.1
      (algebraMap O0Ring R1 ((∏ j ∈ Finset.univ.erase m, dA j) * (∏ j : S, dB j) * nA m))
  let BR1 : MvPolynomial (Fin 4) R1 :=
    ∑ m : S, MvPolynomial.monomial m.1
      (algebraMap O0Ring R1 ((∏ j : S, dA j) * (∏ j ∈ Finset.univ.erase m, dB j) * nB m))
  refine ⟨r, AR1, BR1, hr_ne, ?_⟩
  have hmap_inj : Function.Injective (MvPolynomial.map (σ := Fin 4) r1ToLGamma) :=
    MvPolynomial.map_injective r1ToLGamma r1ToLGamma_injective
  apply hmap_inj
  have hA_eq : MvPolynomial.map r1ToLGamma AR1 = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * AL := by
    ext e
    rw [MvPolynomial.coeff_map, mv_coeff_sum, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ S
    · let e' : S := ⟨e, he⟩
      rw [Finset.sum_eq_single e']
      · rw [MvPolynomial.coeff_monomial]; simp only [e', ↓reduceIte, r1ToLGamma_algebraMap]
        have hsplit : ∏ j : S, dA j = dA e' * ∏ j ∈ Finset.univ.erase e', dA j :=
          (Finset.mul_prod_erase Finset.univ dA (Finset.mem_univ e')).symm
        simp only [dAll, hsplit, map_mul]
        calc
          algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dA j) *
              algebraMap O0Ring LGamma (∏ j : S, dB j) * algebraMap O0Ring LGamma (nA e')
            = algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dA j) *
                algebraMap O0Ring LGamma (∏ j : S, dB j) *
                (algebraMap O0Ring LGamma (dA e') * AL.coeff e) := by rw [← hEqA e']
          _ = _ := by ring
      · intro m _ hme
        have hne : m.1 ≠ e := fun h => hme (Subtype.ext h)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero (fun m _ => by
        have hne : m.1 ≠ e := fun h => he (h ▸ m.2)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]), map_zero]
      have hz : AL.coeff e = 0 := MvPolynomial.notMem_support_iff.mp (fun h => he (Finset.mem_union_left _ h))
      rw [hz, mul_zero]
  have hB_eq : MvPolynomial.map r1ToLGamma BR1 = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * BL := by
    ext e
    rw [MvPolynomial.coeff_map, mv_coeff_sum, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ S
    · let e' : S := ⟨e, he⟩
      rw [Finset.sum_eq_single e']
      · rw [MvPolynomial.coeff_monomial]; simp only [e', ↓reduceIte, r1ToLGamma_algebraMap]
        have hsplit : ∏ j : S, dB j = dB e' * ∏ j ∈ Finset.univ.erase e', dB j :=
          (Finset.mul_prod_erase Finset.univ dB (Finset.mem_univ e')).symm
        simp only [dAll, hsplit, map_mul]
        calc
          algebraMap O0Ring LGamma (∏ j : S, dA j) *
              algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dB j) * algebraMap O0Ring LGamma (nB e')
            = algebraMap O0Ring LGamma (∏ j : S, dA j) *
                algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dB j) *
                (algebraMap O0Ring LGamma (dB e') * BL.coeff e) := by rw [← hEqB e']
          _ = _ := by ring
      · intro m _ hme
        have hne : m.1 ≠ e := fun h => hme (Subtype.ext h)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero (fun m _ => by
        have hne : m.1 ≠ e := fun h => he (h ▸ m.2)
        rw [MvPolynomial.coeff_monomial]; simp only [hne, ↓reduceIte]), map_zero]
      have hz : BL.coeff e = 0 := MvPolynomial.notMem_support_iff.mp (fun h => he (Finset.mem_union_right _ h))
      rw [hz, mul_zero]
  have hQ2_map : MvPolynomial.map r1ToLGamma Q2_R1 = Q2_L := by
    rw [Q2_R1, map_polyQ2, Q2_L]
    congr 1; funext j; exact r1ToLGamma_zVarsR1 j
  have hh_map : MvPolynomial.map r1ToLGamma h_R1 = h_L := by
    rw [h_R1, map_polyCurveH, h_L]
    congr 1; funext j; exact r1ToLGamma_zVarsR1 j
  have hF_map : MvPolynomial.map r1ToLGamma (MvPolynomial.map (algebraMap K R1) F_Z) =
      MvPolynomial.map kToLGamma F_Z := by
    rw [MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ F_Z) (RingHom.ext r1ToLGamma_algebraMap_K)
  have hr_map : r1ToLGamma r = algebraMap O0Ring LGamma dAll := r1ToLGamma_algebraMap dAll
  calc
    MvPolynomial.map r1ToLGamma (MvPolynomial.C r * MvPolynomial.map (algebraMap K R1) F_Z)
      = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * MvPolynomial.map kToLGamma F_Z := by
          rw [map_mul, MvPolynomial.map_C, hr_map, hF_map]
    _ = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * (AL * Q2_L + BL * h_L) := by rw [hAB]
    _ = (MvPolynomial.C (algebraMap O0Ring LGamma dAll) * AL) * Q2_L +
        (MvPolynomial.C (algebraMap O0Ring LGamma dAll) * BL) * h_L := by ring
    _ = MvPolynomial.map r1ToLGamma (AR1 * Q2_R1 + BR1 * h_R1) := by
          rw [← hA_eq, ← hB_eq, ← hQ2_map, ← hh_map, map_add, map_mul, map_mul]

end CurveFinalProof

end FptNormContactMap

end

theorem solution : FptNormContactMap.CurveFinalBundle where
  isSeparated_sC := FptNormContactMap.isSeparated_sC
  globalFunc_isAlgebraic_over_K := FptNormContactMap.globalFunc_isAlgebraic_over_K
  exists_r_FZ_mem_ideal_R1 := FptNormContactMap.exists_r_FZ_mem_ideal_R1
