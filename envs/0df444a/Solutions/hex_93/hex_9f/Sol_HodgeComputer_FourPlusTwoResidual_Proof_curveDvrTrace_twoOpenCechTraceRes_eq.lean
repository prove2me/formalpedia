-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:08:23.372844+00:00
-- url     : https://prove2.me/submissions/1f29232d-4b67-49d9-8185-853cbe9cf689

import Definitions.hex_55.hex_fe.Def_HodgeComputerFPT_CurveDvrTrace_TwoOpen
import Theorems.hex_9f.hex_a2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_curveDvrTrace_ufd_regular

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section LaurentVanishProof

variable {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]

private lemma isScalarTower_poly_laurent : IsScalarTower K D[X] D[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun k => by
    change algebraMap K D[T;T⁻¹] k = Polynomial.toLaurent (Polynomial.C (algebraMap K D k))
    rw [Polynomial.toLaurent_C, LaurentPolynomial.algebraMap_apply]

private def fin2Top : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Fintype.card_fin 2⟩

private lemma powersetCard_fin2_eq (s : Set.powersetCard (Fin 2) 2) : s = fin2Top := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (by simp)

private lemma fin2_ofFinEmb_symm_eq (i : Fin 2) :
    Set.powersetCard.ofFinEmbEquiv.symm fin2Top i = i := by
  have h : ∀ g : Fin 2 ↪o Fin 2, ∀ j : Fin 2, g j = j := by
    intro g j
    have h01 : (g 0).val < (g 1).val := g.strictMono (by decide : (0 : Fin 2) < 1)
    have h0lt : (g 0).val < 2 := (g 0).isLt
    have h1lt : (g 1).val < 2 := (g 1).isLt
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · left; rfl
      · right; rfl
    rcases hj with rfl | rfl
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  exact h _ i

private lemma laurent_coeff_C_mul (d : D) (P : D[T;T⁻¹]) (n : ℤ) :
    (LaurentPolynomial.C d * P).coeff n = d * P.coeff n := by
  have h : LaurentPolynomial.C d * P = d • P := by
    rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
  rw [h, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

theorem laurentRes_map_poly (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[X] 2) :
    laurentRes bD (deRhamMap (toLaurentAlgHom K D) 2 ω) = 0 := by
  let b2P := (polyKaehlerBasis bD).exteriorPower 2
  have hrep := b2P.sum_repr ω
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
    ext s; simp [powersetCard_fin2_eq s]
  rw [huniv, Finset.sum_singleton] at hrep
  rw [← hrep, deRhamMap_smul]
  have hvol : deRhamMap (toLaurentAlgHom K D) 2 (b2P fin2Top) = laurentVolumeForm bD := by
    apply Subtype.ext
    rw [laurentVolumeForm_coe]
    have hb2P_coe : (b2P fin2Top).1 =
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 0) *
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 1) := by
      dsimp only [b2P]
      rw [exteriorPower.basis_apply]
      change ExteriorAlgebra.ιMulti D[X] 2
        (fun i => polyKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
      simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rfl
    change deRhamAlgMap (toLaurentAlgHom K D) (b2P fin2Top).1 = _
    rw [hb2P_coe, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 2
    · rw [polyKaehlerBasis_zero, laurentKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D]
        change KaehlerDifferential.D K D[T;T⁻¹] (Polynomial.toLaurent (Polynomial.C d)) =
          KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.C d)
        rw [Polynomial.toLaurent_C]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        rw [map_smul, ← algebraMap_smul D[X] d, kaehlerMap_smul, hu, map_smul,
          ← algebraMap_smul D[T;T⁻¹] d]
        have hC : toLaurentAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d := by
          change Polynomial.toLaurent (Polynomial.C d) = LaurentPolynomial.C d
          exact Polynomial.toLaurent_C d
        rw [hC]
    · rw [polyKaehlerBasis_one, laurentKaehlerBasis_one, kaehlerMap_D]
      exact congrArg (KaehlerDifferential.D K D[T;T⁻¹]) Polynomial.toLaurent_X
  rw [hvol, laurentRes_apply]
  have hc0 : (toLaurentAlgHom K D (b2P.repr ω fin2Top)).coeff (-1) = 0 := by
    change (Polynomial.toLaurent (b2P.repr ω fin2Top)).coeff (-1) = 0
    rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    change (n : ℤ) = -1 at hn
    omega
  rw [hc0, zero_smul, neg_zero]

/-- Any 2-form regular on `D[z⁻¹]` (via `toLaurentInvAlgHom : X ↦ T (-1)`) has zero Laurent
`z⁻¹`-residue, because `d(z⁻¹) = -z⁻² dz` shifts all powers to `≤ -2`. -/
theorem laurentRes_map_polyInv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[X] 2) :
    laurentRes bD (deRhamMap (toLaurentInvAlgHom K D) 2 ω) = 0 := by
  let b2P := (polyKaehlerBasis bD).exteriorPower 2
  have hrep := b2P.sum_repr ω
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
    ext s; simp [powersetCard_fin2_eq s]
  rw [huniv, Finset.sum_singleton] at hrep
  rw [← hrep, deRhamMap_smul]
  -- Compute `D(T (-1)) = -(T (-2)) • D(T 1)` in `Ω^1_{D[T;T⁻¹]/K}`!
  have hDTneg : KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T (-1)) =
      -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T 1) := by
    have hmul : (LaurentPolynomial.T (1 : ℤ) : D[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have h0 := congrArg (KaehlerDifferential.D K D[T;T⁻¹]) hmul
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    have h1 := congrArg (fun x => (LaurentPolynomial.T (-1) : D[T;T⁻¹]) • x) h0
    rw [smul_zero, smul_add, smul_smul, smul_smul, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add] at h1
    have h10 : (-1 : ℤ) + 1 = 0 := by omega
    have h11 : (-1 : ℤ) + -1 = -2 := by omega
    rw [h10, h11, LaurentPolynomial.T_zero, one_smul] at h1
    exact (eq_neg_of_add_eq_zero_left h1).trans (by rw [neg_smul])
  have hvol : deRhamMap (toLaurentInvAlgHom K D) 2 (b2P fin2Top) =
      -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • laurentVolumeForm bD := by
    apply Subtype.ext
    rw [SetLike.val_smul, laurentVolumeForm_coe]
    have hb2P_coe : (b2P fin2Top).1 =
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 0) *
        ExteriorAlgebra.ι D[X] (polyKaehlerBasis bD 1) := by
      dsimp only [b2P]
      rw [exteriorPower.basis_apply]
      change ExteriorAlgebra.ιMulti D[X] 2
        (fun i => polyKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
      simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      rfl
    change deRhamAlgMap (toLaurentInvAlgHom K D) (b2P fin2Top).1 = _
    rw [hb2P_coe, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    have h0 : kaehlerMap (toLaurentInvAlgHom K D) (polyKaehlerBasis bD 0) =
        laurentKaehlerBasis bD 0 := by
      rw [polyKaehlerBasis_zero, laurentKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D]
        have hC : toLaurentInvAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d :=
          toLaurentInvAlgHom_C d
        rw [hC]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        have hC : toLaurentInvAlgHom K D (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d :=
          toLaurentInvAlgHom_C d
        rw [map_smul, ← algebraMap_smul D[X] d, kaehlerMap_smul, hC, hu, map_smul,
          ← algebraMap_smul D[T;T⁻¹] d]
    have h1 : kaehlerMap (toLaurentInvAlgHom K D) (polyKaehlerBasis bD 1) =
        -(LaurentPolynomial.T (-2) : D[T;T⁻¹]) • laurentKaehlerBasis bD 1 := by
      rw [polyKaehlerBasis_one, laurentKaehlerBasis_one, kaehlerMap_D, toLaurentInvAlgHom_X, hDTneg]
    rw [h0, h1, map_smul, mul_smul_comm]
  rw [hvol, smul_smul, laurentRes_apply]
  -- Show `(toLaurentInvAlgHom K D P * -(T (-2))).coeff (-1) = 0` for every `P : D[X]`!
  have hc0 : ∀ P : D[X],
      (toLaurentInvAlgHom K D P * -(LaurentPolynomial.T (-2) : D[T;T⁻¹])).coeff (-1) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
    | monomial n d =>
      have hmon : toLaurentInvAlgHom K D (Polynomial.monomial n d) =
          LaurentPolynomial.C d * LaurentPolynomial.T (-(n : ℤ)) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurentInvAlgHom_C,
          toLaurentInvAlgHom_X, LaurentPolynomial.T_pow]
        simp
      rw [hmon, mul_neg, mul_assoc, ← LaurentPolynomial.T_add, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, laurent_coeff_C_mul, LaurentPolynomial.T_apply]
      have hne : -(n : ℤ) + -2 ≠ -1 := by omega
      simp [hne]
  rw [hc0, zero_smul, neg_zero]

end LaurentVanishProof

section LaurentTraceVanishProof

theorem laurentTraceRes_vanish_of_poly
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B B₀ : Type u) [CommRing B] [CommRing B₀]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K B₀] [Algebra D[X] B₀] [Algebra B₀ M]
    [IsScalarTower K D[X] B₀] [IsScalarTower K B₀ M] [IsScalarTower D[X] B₀ M]
    [Algebra.IsIntegral D[X] B₀]
    (res₀ : B₀ →ₐ[K] B)
    (hres₀ : (IsScalarTower.toAlgHom K B M).comp res₀ = IsScalarTower.toAlgHom K B₀ M)
    (θ₀ : deRhamModule K B₀ 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (deRhamMap res₀ 2 θ₀) = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  have h1 : IsLocalization.Away (1 : D[X]) D[X] :=
    IsLocalization.away_of_isUnit_of_bijective D[X] isUnit_one Function.bijective_id
  have hreg := HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_ufd_regular (K := K) (A₀ := D[X]) (A := D[X]) (F := F) (M := M)
    (g := 1) one_ne_zero B₀ 2 θ₀
  obtain ⟨η₀, hη₀⟩ := hreg
  have hcomp_map : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2
      (deRhamMap (toLaurentAlgHom K D) 2 η₀) =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (deRhamMap res₀ 2 θ₀)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, hres₀]
    have halg : (IsScalarTower.toAlgHom K D[T;T⁻¹] F).comp (toLaurentAlgHom K D) =
        IsScalarTower.toAlgHom K D[X] F :=
      AlgHom.ext fun P => by
        change algebraMap D[T;T⁻¹] F (algebraMap D[X] D[T;T⁻¹] P) = algebraMap D[X] F P
        rw [← IsScalarTower.algebraMap_apply D[X] D[T;T⁻¹] F]
    rw [halg, hη₀]
  rw [laurentTraceRes_spec bD B _ _ hcomp_map]
  exact laurentRes_map_poly bD η₀

/-- Vanishing of `laurentTraceRes` on 2-forms pulled back from an integral `D[z⁻¹]`-algebra `Binf`
(embedded via `toLaurentInvAlgHom : X ↦ T (-1)`). -/
theorem laurentTraceRes_vanish_of_polyInv
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B Binf : Type u) [CommRing B] [CommRing Binf]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K Binf] [Algebra Binf M] [IsScalarTower K Binf M]
    (φinf : D[X] →ₐ[K] Binf)
    (hintInf : ∀ b : Binf, @IsIntegral D[X] Binf _ _ φinf.toRingHom.toAlgebra b)
    (resInf : Binf →ₐ[K] B)
    (hresInf : (IsScalarTower.toAlgHom K B M).comp resInf = IsScalarTower.toAlgHom K Binf M)
    (hcompat : (IsScalarTower.toAlgHom K Binf M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    (θinf : deRhamModule K Binf 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (deRhamMap resInf 2 θinf) = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  -- Construct the inverted `D[X]`-algebra structure inside `hreg` so local instances never shadow `Algebra D[X] F`!
  let fInvF : D[X] →ₐ[K] F := (IsScalarTower.toAlgHom K D[T;T⁻¹] F).comp (toLaurentInvAlgHom K D)
  have hreg : deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K Binf M) 2 θinf) ∈
      LinearMap.range (deRhamMap fInvF 2) := by
    let algInvF : Algebra D[X] F := fInvF.toRingHom.toAlgebra
    let algInvM : Algebra D[X] M := ((algebraMap F M).comp fInvF.toRingHom).toAlgebra
    let algInvB : Algebra D[X] Binf := φinf.toRingHom.toAlgebra
    have hKInvF : @IsScalarTower K D[X] F _ algInvF.toSMul _ := by
      let := algInvF
      exact IsScalarTower.of_algebraMap_eq fun k => (fInvF.commutes k).symm
    have hKInvM : @IsScalarTower K D[X] M _ algInvM.toSMul _ := by
      let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun k => by
        change algebraMap K M k = algebraMap F M (fInvF (algebraMap K D[X] k))
        rw [fInvF.commutes, ← IsScalarTower.algebraMap_apply K F M]
    have hInvFM : @IsScalarTower D[X] F M algInvF.toSMul _ algInvM.toSMul := by
      let := algInvF; let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hKInvB : @IsScalarTower K D[X] Binf _ algInvB.toSMul _ := by
      let := algInvB
      exact IsScalarTower.of_algebraMap_eq fun k => (φinf.commutes k).symm
    have hInvBM : @IsScalarTower D[X] Binf M algInvB.toSMul _ algInvM.toSMul := by
      let := algInvB; let := algInvM
      exact IsScalarTower.of_algebraMap_eq fun P => by
        have h := AlgHom.congr_fun hcompat P
        change algebraMap F M (algebraMap D[T;T⁻¹] F (toLaurentInvAlgHom K D P)) =
          algebraMap Binf M (φinf P)
        have h' : algebraMap Binf M (φinf P) =
            algebraMap D[T;T⁻¹] M (toLaurentInvAlgHom K D P) := h
        rw [h', IsScalarTower.algebraMap_apply D[T;T⁻¹] F M]
    let invEquiv : D[T;T⁻¹] ≃ₐ[K] D[T;T⁻¹] := (LaurentPolynomial.invert (R := D)).restrictScalars K
    have hinv_comp : ∀ P : D[X], toLaurentInvAlgHom K D P = invEquiv (toLaurentAlgHom K D P) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial n d =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurentInvAlgHom_C, toLaurentInvAlgHom_X]
        change LaurentPolynomial.C d * LaurentPolynomial.T (-1) ^ n =
          LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C d * Polynomial.X ^ n))
        rw [Polynomial.toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C,
          LaurentPolynomial.invert_T, LaurentPolynomial.T_pow]
        simp
    have hFracInv : @IsFractionRing D[X] _ F _ algInvF := by
      let := algInvF
      have hinj : Function.Injective fInvF := by
        have h1 : ∀ P : D[X], fInvF P = algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P)) := by
          intro P; exact congrArg (algebraMap D[T;T⁻¹] F) (hinv_comp P)
        intro P₁ P₂ hEq
        have hEq' : algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P₁)) =
            algebraMap D[T;T⁻¹] F (invEquiv (Polynomial.toLaurent P₂)) := by
          rwa [← h1 P₁, ← h1 P₂]
        exact Polynomial.toLaurent_injective (invEquiv.injective (IsFractionRing.injective D[T;T⁻¹] F hEq'))
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨P, hP⟩
        exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff fInvF hinj).mpr (nonZeroDivisors.ne_zero hP))
      · intro x
        obtain ⟨⟨P, Q⟩, hQx⟩ := IsLocalization.surj D[T;T⁻¹]⁰ x
        let P' := invEquiv.symm P
        let Q' := invEquiv.symm Q.1
        obtain ⟨⟨p₀, ⟨_, m₁, rfl⟩⟩, hp₀⟩ :=
          IsLocalization.surj (Submonoid.powers (Polynomial.X : D[X])) P'
        obtain ⟨⟨q₀, ⟨_, m₂, rfl⟩⟩, hq₀⟩ :=
          IsLocalization.surj (Submonoid.powers (Polynomial.X : D[X])) Q'
        have hp₀' : P' * algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁) = algebraMap D[X] D[T;T⁻¹] p₀ := hp₀
        have hq₀' : Q' * algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂) = algebraMap D[X] D[T;T⁻¹] q₀ := hq₀
        have hq₀_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hq₀'
          have hQ'_ne : Q' ≠ 0 := fun h => nonZeroDivisors.ne_zero Q.2 (by
            simpa [Q'] using congrArg invEquiv h)
          have hX_ne : algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂) ≠ 0 := by
            rw [LaurentPolynomial.algebraMap_X_pow]
            exact (LaurentPolynomial.isUnit_T _).ne_zero
          exact mul_ne_zero hQ'_ne hX_ne hq₀'
        refine ⟨⟨p₀ * Polynomial.X ^ m₂, ⟨q₀ * Polynomial.X ^ m₁,
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hq₀_ne (pow_ne_zero m₁ Polynomial.X_ne_zero))⟩⟩, ?_⟩
        have hcomp_eq : ∀ R : D[X], fInvF R = algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] R)) :=
          fun R => congrArg (algebraMap D[T;T⁻¹] F) (hinv_comp R)
        change x * fInvF (q₀ * Polynomial.X ^ m₁) = fInvF (p₀ * Polynomial.X ^ m₂)
        rw [hcomp_eq, hcomp_eq]
        simp only [map_mul, ← hq₀', ← hp₀', P', Q', AlgEquiv.apply_symm_apply]
        have hQx' : x * algebraMap D[T;T⁻¹] F Q.1 = algebraMap D[T;T⁻¹] F P := hQx
        calc x * (algebraMap D[T;T⁻¹] F Q.1 * algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))))
            = (x * algebraMap D[T;T⁻¹] F Q.1) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) := by ring
          _ = algebraMap D[T;T⁻¹] F P *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₁))) *
                algebraMap D[T;T⁻¹] F (invEquiv (algebraMap D[X] D[T;T⁻¹] (Polynomial.X ^ m₂))) := by rw [hQx']
      · intro x y hxy
        exact ⟨1, by simp [hinj hxy]⟩
    have h1 : IsLocalization.Away (1 : D[X]) D[X] :=
      IsLocalization.away_of_isUnit_of_bijective D[X] isUnit_one Function.bijective_id
    have hIntB : @Algebra.IsIntegral D[X] Binf _ _ algInvB := ⟨hintInf⟩
    let := algInvF
    let := algInvM
    let := algInvB
    have := hKInvF
    have := hKInvM
    have := hInvFM
    have := hKInvB
    have := hInvBM
    have := hFracInv
    have := hIntB
    exact HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_ufd_regular (K := K) (A₀ := D[X]) (A := D[X]) (F := F) (M := M)
      (g := 1) one_ne_zero Binf 2 θinf
  obtain ⟨ηinf, hηinf⟩ := hreg
  have hcomp_map : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2
      (deRhamMap (toLaurentInvAlgHom K D) 2 ηinf) =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (deRhamMap resInf 2 θinf)) := by
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp, hresInf]
    exact hηinf
  rw [laurentTraceRes_spec bD B _ _ hcomp_map]
  exact laurentRes_map_polyInv bD ηinf

end LaurentTraceVanishProof

theorem twoOpenCechTraceRes_eq_of_lift_and_coboundary
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
    [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
    [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
      IsScalarTower.toAlgHom K (Sec sX U₀) M)
    [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
    (φinf : D[X] →ₐ[K] Sec sX Uinf)
    (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
    (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
      IsScalarTower.toAlgHom K (Sec sX Uinf) M)
    (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    {c c' : cechObj sX W 2 1} (hc : cechDiff sX W 2 1 c = 0)
    (e : cechObj sX W 2 0) (hdiff : c' - c = cechDiff sX W 2 0 e)
    (L' : TwoOpenLift sX U₀ Uinf W 2 c') :
    twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L'.θ₀inf := by
  let L := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c hc)
  obtain ⟨η₀, ηinf, hθ⟩ := twoOpen_overlap_form_unique_mod sX hU₀ hUinf W hWaff hWcov 2 e hdiff L L'
  have hvan₀ := laurentTraceRes_vanish_of_poly (K := K) (D := D) (F := F) (M := M)
    bD (Sec sX (U₀ ⊓ Uinf)) (Sec sX U₀) (secRes sX inf_le_left) hres₀ η₀
  have hvanInf := laurentTraceRes_vanish_of_polyInv (K := K) (D := D) (F := F) (M := M)
    bD (Sec sX (U₀ ⊓ Uinf)) (Sec sX Uinf) φinf hintInf (secRes sX inf_le_right) hresInf hcompatInf ηinf
  have hsub : laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L'.θ₀inf -
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L.θ₀inf = 0 := by
    rw [← laurentTraceRes_sub, hθ, laurentTraceRes_sub, hvan₀, hvanInf, sub_zero]
  exact (sub_eq_zero.mp hsub).symm

end FptCech

end

open scoped Polynomial LaurentPolynomial
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham FptCech

universe u

theorem solution
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
    [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
    [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
      IsScalarTower.toAlgHom K (Sec sX U₀) M)
    [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
    (φinf : D[X] →ₐ[K] Sec sX Uinf)
    (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
    (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
      IsScalarTower.toAlgHom K (Sec sX Uinf) M)
    (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    {c c' : cechObj sX W 2 1} (hc : cechDiff sX W 2 1 c = 0)
    (e : cechObj sX W 2 0) (hdiff : c' - c = cechDiff sX W 2 0 e)
    (L' : TwoOpenLift sX U₀ Uinf W 2 c') :
    twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L'.θ₀inf :=
  FptCech.twoOpenCechTraceRes_eq_of_lift_and_coboundary bD sX hU₀ hUinf hres₀ φinf hintInf hresInf hcompatInf W hWaff hWcov hc e hdiff L'
