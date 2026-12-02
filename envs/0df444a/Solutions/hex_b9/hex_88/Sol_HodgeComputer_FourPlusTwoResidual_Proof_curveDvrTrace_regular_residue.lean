-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_regular_residue
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:09:10.93214+00:00
-- url     : https://prove2.me/submissions/b9be13db-c05b-4433-b2a7-708f3553ef95

import Definitions.hex_55.hex_fe.Def_HodgeComputerFPT_CurveDvrTrace_TwoOpen
import Theorems.hex_93.hex_9f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_curveDvrTrace_twoOpenCechTraceRes_eq

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section LaurentBaseChangeProof

theorem laurentRes_baseChange {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ω : deRhamModule K D[T;T⁻¹] 2) :
    deRhamMap (IsScalarTower.toAlgHom K D L) 1 (laurentRes bD ω) =
      laurentRes (baseChangeKaehlerBasis bD) (deRhamMap (laurentBaseChangeAlgHom K D L) 2 ω) := by
  let bL := baseChangeKaehlerBasis (L := L) bD
  let φ := laurentBaseChangeAlgHom K D L
  let P : D[T;T⁻¹] := laurentTwoFormEquiv bD ω
  have hω : ω = P • laurentVolumeForm bD := ((laurentTwoFormEquiv bD).symm_apply_apply ω).symm
  rw [hω, laurentRes_apply, deRhamMap_smul]
  have hvol : deRhamMap φ 2 (laurentVolumeForm bD) = laurentVolumeForm bL := by
    apply Subtype.ext
    rw [laurentVolumeForm_coe bL]
    change deRhamAlgMap φ (laurentVolumeForm bD).1 = _
    rw [laurentVolumeForm_coe bD, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι]
    congr 2
    · rw [laurentKaehlerBasis_zero bD, laurentKaehlerBasis_zero bL, baseChangeKaehlerBasis_zero]
      have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨d, rfl⟩
        rw [KaehlerDifferential.map_D, kaehlerMap_D, KaehlerDifferential.map_D,
          KaehlerDifferential.map_D]
        change KaehlerDifferential.D K L[T;T⁻¹] (φ (LaurentPolynomial.C d)) =
          KaehlerDifferential.D K L[T;T⁻¹] (LaurentPolynomial.C (algebraMap D L d))
        rw [laurentBaseChangeAlgHom_C]
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro d u _ hu
        rw [map_smul, ← algebraMap_smul D[T;T⁻¹] d, kaehlerMap_smul, hu, map_smul,
          ← algebraMap_smul L d, map_smul, ← algebraMap_smul L[T;T⁻¹] (algebraMap D L d)]
        have hC : φ (algebraMap D D[T;T⁻¹] d) = algebraMap L L[T;T⁻¹] (algebraMap D L d) :=
          laurentBaseChangeAlgHom_C d
        rw [hC]
    · rw [laurentKaehlerBasis_one bD, laurentKaehlerBasis_one bL, kaehlerMap_D]
      exact congrArg (KaehlerDifferential.D K L[T;T⁻¹]) (laurentBaseChangeAlgHom_T 1)
  rw [hvol, laurentRes_apply]
  rw [map_neg, deRhamMap_smul]
  congr 1
  have hcoeff : (φ P).coeff (-1) = algebraMap D L (P.coeff (-1)) :=
    AddMonoidAlgebra.coeff_mapAlgHom (IsScalarTower.toAlgHom K D L) P (-1)
  rw [hcoeff]
  congr 1
  apply Subtype.ext
  change deRhamAlgMap (IsScalarTower.toAlgHom K D L) (ExteriorAlgebra.ι D (bD 0)) =
    ExteriorAlgebra.ι L (bL 0)
  rw [deRhamAlgMap_ι, baseChangeKaehlerBasis_zero]
  congr 1
  have hmem : bD 0 ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨d, rfl⟩
    rw [kaehlerMap_D, KaehlerDifferential.map_D]; rfl
  · simp
  · intro u v _ _ hu hv; simp [map_add, hu, hv]
  · intro d u _ hu
    rw [kaehlerMap_smul, map_smul, hu, ← algebraMap_smul L d]; rfl

/-- Compatibility of `laurentTraceRes` under localization to the generic fiber `D → L = Frac(D)`:
for a common rational function field `F = Frac(D[T;T⁻¹]) = Frac(L[T;T⁻¹])`, finite `M / F`, and
`j : B →ₐ[K] BL` compatible with `M`, the map `Ω^1_{D/K} → Ω^1_{L/K}` sends
`laurentTraceRes bD B θ` to `laurentTraceRes (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ)`. -/
theorem laurentTraceRes_baseChange
    {K D L F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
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
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B BL : Type u) [CommRing B] [CommRing BL]
    [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    [Algebra K BL] [Algebra L[T;T⁻¹] BL] [Algebra BL M]
    [IsScalarTower K L[T;T⁻¹] BL] [IsScalarTower K BL M] [IsScalarTower L[T;T⁻¹] BL M]
    [Algebra.IsIntegral L[T;T⁻¹] BL]
    (j : B →ₐ[K] BL)
    (hjM : (IsScalarTower.toAlgHom K BL M).comp j = IsScalarTower.toAlgHom K B M)
    (θ : deRhamModule K B 2) :
    haveI : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    deRhamMap (IsScalarTower.toAlgHom K D L) 1
        (laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ) =
      laurentTraceRes (K := K) (D := L) (F := F) (M := M)
        (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ) := by
  have : Algebra.FormallyEtale D L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  let η : deRhamModule K D[T;T⁻¹] 2 :=
    Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ)
  have hη : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ)
  let ηL : deRhamModule K L[T;T⁻¹] 2 := deRhamMap (laurentBaseChangeAlgHom K D L) 2 η
  have hηL : deRhamMap (IsScalarTower.toAlgHom K L[T;T⁻¹] F) 2 ηL =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K BL M) 2 (deRhamMap j 2 θ)) := by
    dsimp only [ηL]
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hLF, hη,
      ← LinearMap.comp_apply, ← deRhamMap_comp, hjM]
  rw [laurentTraceRes_spec (baseChangeKaehlerBasis bD) BL (deRhamMap j 2 θ) ηL hηL]
  exact laurentRes_baseChange bD η

end LaurentBaseChangeProof

theorem regular_residue_of_finite_P1_cover
    {K D L F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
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
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X XL : Scheme.{u}} [X.IsSeparated] [XL.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sXL : XL ⟶ Spec (CommRingCat.of K))
    {j : XL ⟶ X} (hj : j ≫ sX = sXL)
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (hU₀L : IsAffineOpen (j ⁻¹ᵁ U₀)) (hUinfL : IsAffineOpen (j ⁻¹ᵁ Uinf))
    -- Integral `ℙ¹_D`-cover structure on `X`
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
    -- Integral `ℙ¹_L`-cover structure on `XL`
    [Algebra L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower K L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [Algebra (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower K L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower L[X] (Sec sXL (j ⁻¹ᵁ U₀)) M] [Algebra.IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ U₀))]
    (hres₀L : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_left) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀)) M)
    [Algebra (Sec sXL (j ⁻¹ᵁ Uinf)) M] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ Uinf)) M]
    (φinfL : L[X] →ₐ[K] Sec sXL (j ⁻¹ᵁ Uinf))
    (hintInfL : ∀ b : Sec sXL (j ⁻¹ᵁ Uinf),
      @IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ Uinf)) _ _ φinfL.toRingHom.toAlgebra b)
    (hresInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_right) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M)
    (hcompatInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M).comp φinfL =
      (IsScalarTower.toAlgHom K L[T;T⁻¹] M).comp (toLaurentInvAlgHom K L))
    -- Compatibility of `j^*` on `U₀ ⊓ Uinf` with `M`
    (hjM : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secPullback hj (U := U₀ ⊓ Uinf) (V := j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf) (fun _ hx => hx)) =
      IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M)
    -- Finite affine cover `W` of `X` whose pullback is affine on `XL`
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWaffL : ∀ i, IsAffineOpen (j ⁻¹ᵁ W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : cechObj sX W 2 1) (hc : cechDiff sX W 2 1 c = 0) :
    have : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    have hWcovL : ⨆ i : Fin m, j ⁻¹ᵁ W i = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin m, j ⁻¹ᵁ W i) ↔ True
      simp only [iff_true, Opens.mem_iSup]
      have hxTop : j.base x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxTop
      exact ⟨i, hi⟩
    have hcL : cechDiff sXL (fun i => j ⁻¹ᵁ W i) 2 1
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) = 0 := by
      rw [cechDiff_cechPullback, hc, map_zero]
    let η := twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc
    (∀ L_lift : TwoOpenLift sX U₀ Uinf W 2 c,
      η = laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L_lift.θ₀inf) ∧
    (∀ (c' : cechObj sX W 2 1) (hc' : cechDiff sX W 2 1 c' = 0) (e : cechObj sX W 2 0),
      c' - c = cechDiff sX W 2 0 e →
      twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c' hc' = η) ∧
    (deRhamMap (IsScalarTower.toAlgHom K D L) 1 η =
      twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
        (baseChangeKaehlerBasis bD) sXL hU₀L hUinfL (fun i => j ⁻¹ᵁ W i) hWaffL hWcovL
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) hcL) := by
  have : Algebra.FormallyEtale D L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
  have hWcovL : ⨆ i : Fin m, j ⁻¹ᵁ W i = ⊤ := by
    apply Opens.ext; ext x
    change x ∈ (⨆ i : Fin m, j ⁻¹ᵁ W i) ↔ True
    simp only [iff_true, Opens.mem_iSup]
    have hxTop : j.base x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxTop
    exact ⟨i, hi⟩
  have hcL : cechDiff sXL (fun i => j ⁻¹ᵁ W i) 2 1
      (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) = 0 := by
    rw [cechDiff_cechPullback, hc, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro L_lift
    exact HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq bD sX hU₀ hUinf
      hres₀ φinf hintInf hresInf hcompatInf W hWaff hWcov hc 0
      (by rw [sub_self, map_zero]) L_lift
  · intro c' hc' e hdiff
    let L_lift := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c' hc')
    exact (HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq bD sX hU₀ hUinf
      hres₀ φinf hintInf hresInf hcompatInf W hWaff hWcov hc e hdiff L_lift).symm
  · let L_lift := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf W hWaff hWcov 2 c hc)
    let L_pull := L_lift.pullback hj
    have h1 := laurentTraceRes_baseChange (K := K) (D := D) (L := L) (F := F) (M := M)
      hLF bD (Sec sX (U₀ ⊓ Uinf)) (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))
      (secPullback hj (U := U₀ ⊓ Uinf) (V := j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf) (fun _ hx => hx))
      hjM L_lift.θ₀inf
    have h2 := HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq
      (K := K) (D := L) (F := F) (M := M)
      (baseChangeKaehlerBasis bD) sXL hU₀L hUinfL
      hres₀L φinfL hintInfL hresInfL hcompatInfL
      (fun i => j ⁻¹ᵁ W i) hWaffL hWcovL hcL 0
      (by rw [sub_self, map_zero]) L_pull
    exact h1.trans h2.symm

end FptCech

end

open scoped Polynomial LaurentPolynomial nonZeroDivisors
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham FptCech

universe u

theorem solution
    {K D L F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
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
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X XL : Scheme.{u}} [X.IsSeparated] [XL.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sXL : XL ⟶ Spec (CommRingCat.of K))
    {j : XL ⟶ X} (hj : j ≫ sX = sXL)
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (hU₀L : IsAffineOpen (j ⁻¹ᵁ U₀)) (hUinfL : IsAffineOpen (j ⁻¹ᵁ Uinf))
    -- Integral `ℙ¹_D`-cover structure on `X`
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
    -- Integral `ℙ¹_L`-cover structure on `XL`
    [Algebra L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower K L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [IsScalarTower L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf))]
    [Algebra L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [Algebra (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower K L[X] (Sec sXL (j ⁻¹ᵁ U₀))] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ U₀)) M]
    [IsScalarTower L[X] (Sec sXL (j ⁻¹ᵁ U₀)) M] [Algebra.IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ U₀))]
    (hres₀L : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_left) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀)) M)
    [Algebra (Sec sXL (j ⁻¹ᵁ Uinf)) M] [IsScalarTower K (Sec sXL (j ⁻¹ᵁ Uinf)) M]
    (φinfL : L[X] →ₐ[K] Sec sXL (j ⁻¹ᵁ Uinf))
    (hintInfL : ∀ b : Sec sXL (j ⁻¹ᵁ Uinf),
      @IsIntegral L[X] (Sec sXL (j ⁻¹ᵁ Uinf)) _ _ φinfL.toRingHom.toAlgebra b)
    (hresInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secRes sXL inf_le_right) = IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M)
    (hcompatInfL : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ Uinf)) M).comp φinfL =
      (IsScalarTower.toAlgHom K L[T;T⁻¹] M).comp (toLaurentInvAlgHom K L))
    -- Compatibility of `j^*` on `U₀ ⊓ Uinf` with `M`
    (hjM : (IsScalarTower.toAlgHom K (Sec sXL (j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf)) M).comp
        (secPullback hj (U := U₀ ⊓ Uinf) (V := j ⁻¹ᵁ U₀ ⊓ j ⁻¹ᵁ Uinf) (fun _ hx => hx)) =
      IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M)
    -- Finite affine cover `W` of `X` whose pullback is affine on `XL`
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWaffL : ∀ i, IsAffineOpen (j ⁻¹ᵁ W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : cechObj sX W 2 1) (hc : cechDiff sX W 2 1 c = 0) :
    have : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    have hWcovL : ⨆ i : Fin m, j ⁻¹ᵁ W i = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin m, j ⁻¹ᵁ W i) ↔ True
      simp only [iff_true, Opens.mem_iSup]
      have hxTop : j.base x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxTop
      exact ⟨i, hi⟩
    have hcL : cechDiff sXL (fun i => j ⁻¹ᵁ W i) 2 1
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) = 0 := by
      rw [cechDiff_cechPullback, hc, map_zero]
    let η := twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc
    (∀ L_lift : TwoOpenLift sX U₀ Uinf W 2 c,
      η = laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L_lift.θ₀inf) ∧
    (∀ (c' : cechObj sX W 2 1) (hc' : cechDiff sX W 2 1 c' = 0) (e : cechObj sX W 2 0),
      c' - c = cechDiff sX W 2 0 e →
      twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c' hc' = η) ∧
    (deRhamMap (IsScalarTower.toAlgHom K D L) 1 η =
      twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
        (baseChangeKaehlerBasis bD) sXL hU₀L hUinfL (fun i => j ⁻¹ᵁ W i) hWaffL hWcovL
        (cechPullback hj (fun i => le_refl (j ⁻¹ᵁ W i)) 2 1 c) hcL) :=
  FptCech.regular_residue_of_finite_P1_cover hLF bD sX sXL hj hU₀ hUinf hU₀L hUinfL hres₀ φinf hintInf hresInf hcompatInf hres₀L φinfL hintInfL hresInfL hcompatInfL hjM W hWaff hWaffL hWcov c hc
