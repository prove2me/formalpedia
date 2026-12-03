-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_dvr_helpers
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:02:25.595419+00:00
-- url     : https://prove2.me/submissions/09965f07-090a-4909-8b6d-86f3d7880dad

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_d0.hex_16.Def_HodgeComputerFPT_GlobalOneForm_RegBundleDvr
import Theorems.hex_23.hex_70.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_comp

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegDvrHelpersProof

private abbrev exists_dvr_oneForm_component := @RegCompBundle.exists_dvr_oneForm_component HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_comp

private lemma pderiv_dehom_comm {L F : Type*} [CommRing L] [CommRing F] [Algebra L F]
    (z : F) (j : Fin 2) (P : MvPolynomial (Fin 4) L) :
    let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    MvPolynomial.pderiv j (dehom P) = dehom (MvPolynomial.pderiv ⟨j.1 + 2, by omega⟩ P) := by
  intro dehom
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    have hXk : MvPolynomial.pderiv j (dehom (MvPolynomial.X k)) =
        dehom (MvPolynomial.pderiv ⟨j.1 + 2, by omega⟩ (MvPolynomial.X k)) := by
      fin_cases j <;> fin_cases k <;> simp [dehom, MvPolynomial.pderiv_X]
    rw [hXk]

private lemma coeff_T_neg37_mul_toLaurent {R : Type*} [CommRing R] (p : Polynomial R) :
    (LaurentPolynomial.T (-37) * Polynomial.toLaurent p).coeff (-1) = p.coeff 36 := by
  induction p using Polynomial.induction_on' with
  | add u v hu hv =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hv, Polynomial.coeff_add]
  | monomial n d =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      LaurentPolynomial.T_pow, mul_one, mul_comm (LaurentPolynomial.C d), ← mul_assoc, ← LaurentPolynomial.T_add,
      mul_comm (LaurentPolynomial.T _), ← LaurentPolynomial.single_eq_C_mul_T, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial]
    change Finsupp.single ((-37 : ℤ) + (n : ℤ)) d (-1) = _
    rw [Finsupp.single_apply]
    by_cases hn : n = 36
    · subst hn; simp
    · have hne : (-37 : ℤ) + (n : ℤ) ≠ -1 := by omega
      simp [hn, hne]

private lemma deRham1OfKaehler_sum {A ι : Type*} [CommRing A] [Algebra K A]
    (s : Finset ι) (f : ι → KaehlerDifferential K A) :
    deRham1OfKaehler (∑ i ∈ s, f i) = ∑ i ∈ s, deRham1OfKaehler (f i) := by
  apply Subtype.ext
  simp only [deRham1OfKaehler, Submodule.coe_sum, map_sum]

private lemma dvr_lift_etaL_gl_descend
    {D : Type} [CommRing D] [Algebra K D] [Algebra D LGamma] [IsScalarTower K D LGamma]
    (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (ηSum : KaehlerDifferential K D)
    (hηSum_map : KaehlerDifferential.map K K D LGamma ηSum =
      (algRes 37 A' (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma testNumR1))) •
        KaehlerDifferential.D K LGamma tParamL) :
    ∃ ηD : KaehlerDifferential K D, KaehlerDifferential.map K K D LGamma ηD = etaL := by
  let ML := M.map (algebraMap K LGamma)
  refine ⟨M.det • ηSum, ?_⟩
  rw [LinearMap.map_smul_of_tower, hηSum_map, ← smul_assoc]
  have hdet_eq : algebraMap K LGamma M.det = ML.det := RingHom.map_det (algebraMap K LGamma) M
  have hMdet_L : IsUnit ML.det := by
    rw [← hdet_eq]; exact hM.map (algebraMap K LGamma)
  have hartL_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, artMatL i j * MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j) := fun i => by
    have h1 := congrArg (MvPolynomial.map r1ToLGamma) (artMatR1_eq i)
    simp only [map_pow, MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_map] at h1
    exact h1
  have hgl := algRes_gl_equiv ML hMdet_L (by decide : 1 ≤ 37) (by decide : 1 ≤ 37)
    artMatL A' hartL_eq hA'_eq (MvPolynomial.map r1ToLGamma testNumR1)
  rw [Algebra.smul_def, hdet_eq, hgl]
  dsimp only [etaL, etaR1, etaCoeffR1]
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul LGamma (algRes 37 artMatR1 testNumR1)]
  have ht : algebraMap R1 LGamma tParamR1 = tParamL := r1ToLGamma_tParamR1
  rw [ht]
  congr 1
  exact (algRes_map r1ToLGamma 37 artMatR1 testNumR1).symm

private lemma dvr_lift_etaL_comp
    {D F : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F]
    [Algebra K D] [Algebra K F]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsFractionRing D LGamma] [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det)
    {m : ℕ} (hm : 3 ≤ m)
    {H₂D H₃D : MvPolynomial (Fin 4) D}
    (hH₂_mem : MvPolynomial.map (algebraMap D LGamma) H₂D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (hH₂_hom : H₂D.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂D.support, e 3 = 0)
    (hH₂_mon : H₂D.coeff (Finsupp.single 2 m) = 1)
    (hH₃_mem : MvPolynomial.map (algebraMap D LGamma) H₃D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (hH₃_hom : H₃D.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃D.support, e 2 = 0)
    (hH₃_mon : H₃D.coeff (Finsupp.single 3 m) = 1)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (hFin_AF :
      let zF : F := algebraMap LGamma[X] F Polynomial.X
      let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
          ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
      let fF : Fin 2 → MvPolynomial (Fin 2) F :=
        ![dehomF (linChangeHom (M.map (algebraMap K LGamma)) Q2_L),
          dehomF (linChangeHom (M.map (algebraMap K LGamma)) h_L)]
      FiniteDimensional F (MvPolynomial (Fin 2) F ⧸ Ideal.span (Set.range fF)))
    (Jinv_AF :
      let zF : F := algebraMap LGamma[X] F Polynomial.X
      let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
          ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
      let fF : Fin 2 → MvPolynomial (Fin 2) F :=
        ![dehomF (linChangeHom (M.map (algebraMap K LGamma)) Q2_L),
          dehomF (linChangeHom (M.map (algebraMap K LGamma)) h_L)]
      MvPolynomial (Fin 2) F ⧸ Ideal.span (Set.range fF))
    (hJinv_AF :
      let zF : F := algebraMap LGamma[X] F Polynomial.X
      let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
          ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
      let fF : Fin 2 → MvPolynomial (Fin 2) F :=
        ![dehomF (linChangeHom (M.map (algebraMap K LGamma)) Q2_L),
          dehomF (linChangeHom (M.map (algebraMap K LGamma)) h_L)]
      Jinv_AF * Ideal.Quotient.mk (Ideal.span (Set.range fF))
        (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det = 1) :
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let ML := M.map (algebraMap K LGamma)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
        ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
    let fF : Fin 2 → MvPolynomial (Fin 2) F := ![dehomF (linChangeHom ML Q2_L), dehomF (linChangeHom ML h_L)]
    let IA : Ideal (MvPolynomial (Fin 2) F) := Ideal.span (Set.range fF)
    let AF := MvPolynomial (Fin 2) F ⧸ IA
    let numPolyL : MvPolynomial (Fin 4) LGamma :=
      (A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) * linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1)
    let numAF : AF := Ideal.Quotient.mk IA (dehomF numPolyL)
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    ∀ 𝔪 : MaximalSpectrum AF,
      ∃ (ηD : KaehlerDifferential K D) (ωL : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
        deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηD) = FptCech.laurentRes bL ωL ∧
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωL =
          (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 *
            Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal (numAF * Jinv_AF)))) •
            HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) := by
  intro ML zF dehomF fF IA AF numPolyL numAF bL rL 𝔪
  let Q2' := linChangeHom ML Q2_L
  let h' := linChangeHom ML h_L
  let M_fld := AF ⧸ 𝔪.asIdeal
  let _ : Field M_fld := Ideal.Quotient.field 𝔪.asIdeal
  have _ : FiniteDimensional F AF := hFin_AF
  have _ : FiniteDimensional F M_fld :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F 𝔪.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  let qM : MvPolynomial (Fin 2) F →ₐ[F] M_fld :=
    (Ideal.Quotient.mkₐ F 𝔪.asIdeal).comp (Ideal.Quotient.mkₐ F IA)
  let u₂ : M_fld := qM (MvPolynomial.X 0)
  let u₃ : M_fld := qM (MvPolynomial.X 1)
  let vM : Fin 4 → M_fld := ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
  have hqM_dehom : ∀ P : MvPolynomial (Fin 4) LGamma, qM (dehomF P) = MvPolynomial.aeval vM P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.aeval_C,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u i hu =>
      rw [map_mul, map_mul, map_mul, hu]
      congr 1
      fin_cases i <;> simp [dehomF, vM, u₂, u₃, ← MvPolynomial.algebraMap_eq, zF]
      exact (IsScalarTower.algebraMap_apply LGamma[X] F M_fld Polynomial.X).symm
  have hQ2_M : MvPolynomial.aeval vM Q2' = 0 := by
    rw [← hqM_dehom]
    have hmem : dehomF Q2' ∈ IA := Ideal.subset_span ⟨0, rfl⟩
    change Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk IA (dehomF Q2')) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hh_M : MvPolynomial.aeval vM h' = 0 := by
    rw [← hqM_dehom]
    have hmem : dehomF h' ∈ IA := Ideal.subset_span ⟨1, rfl⟩
    change Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk IA (dehomF h')) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hJinv_M : Ideal.Quotient.mk 𝔪.asIdeal Jinv_AF *
      (MvPolynomial.aeval vM (MvPolynomial.pderiv 2 Q2') * MvPolynomial.aeval vM (MvPolynomial.pderiv 3 h') -
       MvPolynomial.aeval vM (MvPolynomial.pderiv 3 Q2') * MvPolynomial.aeval vM (MvPolynomial.pderiv 2 h')) = 1 := by
    have h1 := congrArg (Ideal.Quotient.mk 𝔪.asIdeal) hJinv_AF
    rw [map_mul, map_one] at h1
    have hdet : (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det =
        MvPolynomial.pderiv 0 (dehomF Q2') * MvPolynomial.pderiv 1 (dehomF h') -
        MvPolynomial.pderiv 1 (dehomF Q2') * MvPolynomial.pderiv 0 (dehomF h') := by
      dsimp only [Q2', h', fF]; simp [Matrix.det_fin_two]
    have hmk : Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk IA
        (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det) =
        MvPolynomial.aeval vM (MvPolynomial.pderiv 2 Q2') * MvPolynomial.aeval vM (MvPolynomial.pderiv 3 h') -
        MvPolynomial.aeval vM (MvPolynomial.pderiv 3 Q2') * MvPolynomial.aeval vM (MvPolynomial.pderiv 2 h') := by
      change qM _ = _
      rw [hdet, pderiv_dehom_comm zF 0 Q2', pderiv_dehom_comm zF 1 h', pderiv_dehom_comm zF 1 Q2',
        pderiv_dehom_comm zF 0 h', map_sub, map_mul, map_mul, hqM_dehom, hqM_dehom, hqM_dehom, hqM_dehom]
      rfl
    rwa [hmk] at h1
  obtain ⟨ηD, ωL, hres, hmap⟩ := exists_dvr_oneForm_component (D := D) (F := F) (M_fld := M_fld)
    hLF bD ϖ hϖ M hM hm hH₂_mem hH₂_hom hH₂_no3 hH₂_mon hH₃_mem hH₃_hom hH₃_no2 hH₃_mon
    A' hA'_hom hA'_eq u₂ u₃ (Ideal.Quotient.mk 𝔪.asIdeal Jinv_AF) hQ2_M hh_M hJinv_M
  refine ⟨ηD, ωL, hres, ?_⟩
  have hnum_eq : MvPolynomial.aeval ![1, algebraMap F M_fld zF, u₂, u₃] numPolyL =
      Ideal.Quotient.mk 𝔪.asIdeal numAF := by
    have hv : (![1, algebraMap F M_fld zF, u₂, u₃] : Fin 4 → M_fld) = vM := by
      funext j; fin_cases j <;> rfl
    rw [hv, ← hqM_dehom numPolyL]; rfl
  rw [map_mul, ← hnum_eq]
  exact hmap

private lemma dvr_lift_etaL_map_eq
    {D : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra D LGamma] [IsScalarTower K D LGamma] [IsFractionRing D LGamma]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ηSum : KaehlerDifferential K D)
    (ωSum : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2)
    (resPoly : Polynomial LGamma) (c : LGamma)
    (hres_sum :
      haveI : Algebra.FormallyEtale D LGamma :=
        Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηSum) =
        FptCech.laurentRes (FptCech.baseChangeKaehlerBasis (L := LGamma) bD) ωSum)
    (hωSum_eq :
      haveI : Algebra.FormallyEtale D LGamma :=
        Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
      let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
      let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
      ωSum = (-(LaurentPolynomial.C rL * LaurentPolynomial.T (-37) * Polynomial.toLaurent resPoly)) •
        FptCech.laurentVolumeForm bL)
    (hresPoly_36 : resPoly.coeff 36 = c) :
    KaehlerDifferential.map K K D LGamma ηSum = c • KaehlerDifferential.D K LGamma tParamL := by
  have : Algebra.FormallyEtale D LGamma :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
  let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
  let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
  let P_laurent : LGamma[T;T⁻¹] :=
    -(LaurentPolynomial.C rL * LaurentPolynomial.T (-37) * Polynomial.toLaurent resPoly)
  have hcoeff_m1 : P_laurent.coeff (-1) = -(rL * resPoly.coeff 36) := by
    dsimp only [P_laurent]
    rw [AddMonoidAlgebra.coeff_neg, show LaurentPolynomial.C rL * LaurentPolynomial.T (-37) * Polynomial.toLaurent resPoly =
        rL • (LaurentPolynomial.T (-37) * Polynomial.toLaurent resPoly) by
        rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def, mul_assoc],
      AddMonoidAlgebra.coeff_smul, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
      coeff_T_neg37_mul_toLaurent]
  have hdt_rL : KaehlerDifferential.D K LGamma tParamL = rL • bL 0 := by
    have hrep := bL.sum_repr (KaehlerDifferential.D K LGamma tParamL)
    rw [Fin.sum_univ_one] at hrep; exact hrep.symm
  apply deRham1OfKaehler_injective
  rw [hres_sum, hωSum_eq, FptCech.laurentRes_apply, hcoeff_m1, hdt_rL, smul_smul, hresPoly_36]
  apply Subtype.ext
  change -( -(rL * c) • (ExteriorAlgebra.ι LGamma (bL 0))) =
    ExteriorAlgebra.ι LGamma ((c * rL) • bL 0)
  rw [neg_smul, neg_neg, map_smul, mul_comm rL c]

/-- Laurent residue identification and `GL_4`-equivariance finale for `exists_dvr_lift_etaL`. -/
private lemma dvr_lift_etaL_gl_equiv
    {D F : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F]
    [Algebra K D] [Algebra K F]
    [Algebra D LGamma] [Algebra LGamma F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsFractionRing D LGamma] [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    (hF_C : ∀ a : LGamma, algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.C a) = algebraMap LGamma F a)
    (hF_T : algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.T (-37)) =
      (algebraMap LGamma[X] F Polynomial.X)⁻¹ ^ 37)
    (hF_toL : ∀ p : Polynomial LGamma,
      algebraMap LGamma[T;T⁻¹] F (Polynomial.toLaurent p) = algebraMap LGamma[X] F p)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j))) :
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let ML := M.map (algebraMap K LGamma)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    ∀ (ηSum : KaehlerDifferential K D) (ωSum : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2)
      (resPoly : Polynomial LGamma),
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηSum) = FptCech.laurentRes bL ωSum →
      HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωSum =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * algebraMap LGamma[X] F resPoly)) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) →
      resPoly.coeff 36 = algRes 37 A' (linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1)) →
      ∃ ηD : KaehlerDifferential K D, KaehlerDifferential.map K K D LGamma ηD = etaL := by
  intro ML zF bL rL ηSum ωSum resPoly hres_sum hmap_sum hresPoly_36
  have : Algebra.FormallyEtale D LGamma :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
  let P_laurent : LGamma[T;T⁻¹] :=
    -(LaurentPolynomial.C rL * LaurentPolynomial.T (-37) * Polynomial.toLaurent resPoly)
  have hωSum_eq : ωSum = P_laurent • FptCech.laurentVolumeForm bL := by
    apply FptCech.deRhamMap_laurent_two_injective (K := K) (D := LGamma) (F := F) bL
    rw [hmap_sum, HodgeComputer.CechDeRham.deRhamMap_smul]
    congr 1
    dsimp only [P_laurent]
    rw [IsScalarTower.coe_toAlgHom', map_neg, map_mul, map_mul, hF_C, hF_T, hF_toL]
  have hηSum_map := dvr_lift_etaL_map_eq bD ηSum ωSum resPoly
    (algRes 37 A' (linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1)))
    hres_sum hωSum_eq hresPoly_36
  exact dvr_lift_etaL_gl_descend M hM A' hA'_eq ηSum hηSum_map

/-- Sum per-component DVR 1-forms and Laurent 2-forms across maximal ideals of an Artinian
`F`-algebra `AF` using the CRT trace sum formula. -/
private lemma dvr_lift_etaL_sum
    {D F AF : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [CommRing AF]
    [Algebra K D] [Algebra K F] [Algebra D LGamma] [Algebra LGamma F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F] [Algebra F AF]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsFractionRing D LGamma]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (xAF : AF)
    (hFinMax : Finite (MaximalSpectrum AF))
    (hTraceSum : ∀ (a : AF) [Fintype (MaximalSpectrum AF)], Algebra.trace F AF a =
      ∑ 𝔪 : MaximalSpectrum AF, Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal a))
    (hcomp :
      haveI : Algebra.FormallyEtale D LGamma :=
        Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
      let zF : F := algebraMap LGamma[X] F Polynomial.X
      let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
      let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
      ∀ 𝔪 : MaximalSpectrum AF,
        ∃ (ηD : KaehlerDifferential K D) (ωL : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
          deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηD) = FptCech.laurentRes bL ωL ∧
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωL =
            (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 *
              Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal xAF))) •
              HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)) :
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    ∃ (ηSum : KaehlerDifferential K D) (ωSum : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηSum) = FptCech.laurentRes bL ωSum ∧
      HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωSum =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * Algebra.trace F AF xAF)) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) := by
  classical
  have : Algebra.FormallyEtale D LGamma :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
  have : Fintype (MaximalSpectrum AF) := Fintype.ofFinite _
  let zF : F := algebraMap LGamma[X] F Polynomial.X
  let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
  let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
  let ηSum : KaehlerDifferential K D := ∑ 𝔪 : MaximalSpectrum AF, Classical.choose (hcomp 𝔪)
  let ωSum : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2 :=
    ∑ 𝔪 : MaximalSpectrum AF, Classical.choose (Classical.choose_spec (hcomp 𝔪))
  refine ⟨ηSum, ωSum, ?_, ?_⟩
  · dsimp only [ηSum, ωSum]
    rw [map_sum (KaehlerDifferential.map K K D LGamma), deRham1OfKaehler_sum, map_sum (FptCech.laurentRes bL)]
    refine Finset.sum_congr rfl fun 𝔪 _ => (Classical.choose_spec (Classical.choose_spec (hcomp 𝔪))).1
  · dsimp only [ωSum]
    rw [map_sum]
    have hterm : ∀ 𝔪 : MaximalSpectrum AF,
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2
          (Classical.choose (Classical.choose_spec (hcomp 𝔪))) =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 *
          Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal xAF))) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) :=
      fun 𝔪 => (Classical.choose_spec (Classical.choose_spec (hcomp 𝔪))).2
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    rw [hTraceSum xAF, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Scheja-Storch trace and upper-triangular residue identification for an opaque homogeneous
degree-9 numerator `Φ`. -/
private lemma dvr_lift_etaL_finish
    {D F : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F]
    [Algebra K D] [Algebra K F]
    [Algebra D LGamma] [Algebra LGamma F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsFractionRing D LGamma] [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (M : Matrix (Fin 4) (Fin 4) K)
    {m : ℕ} (hm : 3 ≤ m)
    {H₂L H₃L B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) LGamma}
    (hH₂L_hom : H₂L.IsHomogeneous m) (hH₂L_no3 : ∀ e ∈ H₂L.support, e 3 = 0)
    (hH₂L_mon : H₂L.coeff (Finsupp.single 2 m) = 1)
    (hB₂₀_hom : B₂₀.IsHomogeneous (m - 2)) (hB₂₁_hom : B₂₁.IsHomogeneous (m - 3))
    (hH₂L_eq : H₂L = B₂₀ * linChangeHom (M.map (algebraMap K LGamma)) Q2_L +
      B₂₁ * linChangeHom (M.map (algebraMap K LGamma)) h_L)
    (hH₃L_hom : H₃L.IsHomogeneous m) (hH₃L_no2 : ∀ e ∈ H₃L.support, e 2 = 0)
    (hH₃L_mon : H₃L.coeff (Finsupp.single 3 m) = 1)
    (hB₃₀_hom : B₃₀.IsHomogeneous (m - 2)) (hB₃₁_hom : B₃₁.IsHomogeneous (m - 3))
    (hH₃L_eq : H₃L = B₃₀ * linChangeHom (M.map (algebraMap K LGamma)) Q2_L +
      B₃₁ * linChangeHom (M.map (algebraMap K LGamma)) h_L)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (Φ : MvPolynomial (Fin 4) LGamma) (hΦ_hom : Φ.IsHomogeneous 9) :
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let ML := M.map (algebraMap K LGamma)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
        ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, Polynomial.X, 0] H₂L
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, 0, Polynomial.X] H₃L
    let fF : Fin 2 → MvPolynomial (Fin 2) F := ![dehomF (linChangeHom ML Q2_L), dehomF (linChangeHom ML h_L)]
    let UF : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F) :=
      Matrix.of ![![dehomF B₂₀, dehomF B₂₁], ![dehomF B₃₀, dehomF B₃₁]]
    let IA : Ideal (MvPolynomial (Fin 2) F) := Ideal.span (Set.range fF)
    let AF := MvPolynomial (Fin 2) F ⧸ IA
    let numPolyL : MvPolynomial (Fin 4) LGamma := (A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) * Φ
    let numAF : AF := Ideal.Quotient.mk IA (dehomF numPolyL)
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    (∀ i : Fin 2, ((![p₂F, p₃F] : Fin 2 → Polynomial F) i).Monic) →
    (∀ i : Fin 2, 0 < ((![p₂F, p₃F] : Fin 2 → Polynomial F) i).natDegree) →
    (∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) ((![p₂F, p₃F] : Fin 2 → Polynomial F) i) =
      ∑ j : Fin 2, UF i j * fF j) →
    Finite (MaximalSpectrum AF) →
    (∀ (a : AF) [Fintype (MaximalSpectrum AF)], Algebra.trace F AF a =
      ∑ 𝔪 : MaximalSpectrum AF, Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal a)) →
    ∀ (Jinv_AF : AF),
    (Jinv_AF * Ideal.Quotient.mk IA (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det = 1) →
    (∀ 𝔪 : MaximalSpectrum AF,
      ∃ (ηD : KaehlerDifferential K D) (ωL : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
        deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηD) = FptCech.laurentRes bL ωL ∧
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωL =
          (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 *
            Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal (numAF * Jinv_AF)))) •
            HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)) →
    ∃ (ηSum : KaehlerDifferential K D) (ωSum : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2)
      (resPoly : Polynomial LGamma),
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηSum) = FptCech.laurentRes bL ωSum ∧
      HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωSum =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * algebraMap LGamma[X] F resPoly)) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) ∧
      resPoly.coeff 36 = algRes 37 A' Φ := by
  intro ML zF dehomF p₂F p₃F fF UF IA AF numPolyL numAF bL rL
    hpF_mon hpF_pos hUF hFinMax hTraceSum Jinv_AF hJinv_AF hcomp
  obtain ⟨ηSum, ωSum, hres_sum, hmap_sum⟩ :=
    dvr_lift_etaL_sum (D := D) (F := F) (AF := AF) bD (numAF * Jinv_AF) hFinMax hTraceSum hcomp
  have htr_eta : Algebra.trace F AF (numAF * Jinv_AF) =
      mvMu ![p₂F, p₃F] (dehomF ((B₂₀ * B₃₁ - B₂₁ * B₃₀) * numPolyL)) := by
    rw [schejaStorch_trace_mul_inv_eq hpF_mon hpF_pos UF hUF hJinv_AF numAF]
    have hdetU : UF.det = dehomF (B₂₀ * B₃₁ - B₂₁ * B₃₀) := by
      simp [UF, Matrix.det_fin_two, map_sub, map_mul]
    exact congrArg (mvMu ![p₂F, p₃F]) (by rw [hdetU, LinearMap.mulRight_apply, mul_comm, ← map_mul])
  have hH₂L_eq' : H₂L = B₂₀ * linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly 0)) +
      B₂₁ * linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly 1)) := by
    rw [dvr_Art_map M 0, dvr_Art_map M 1]; exact hH₂L_eq
  have hH₃L_eq' : H₃L = B₃₀ * linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly 0)) +
      B₃₁ * linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly 1)) := by
    rw [dvr_Art_map M 0, dvr_Art_map M 1]; exact hH₃L_eq
  obtain ⟨resPoly, hresPoly_eq, hresPoly_36⟩ := upperTriangular_mvMu_eq_algRes (L := LGamma) (F := F)
    A' hA'_hom hA'_eq hm hH₂L_hom hH₂L_no3 hH₂L_mon hB₂₀_hom hB₂₁_hom hH₂L_eq'
    hH₃L_hom hH₃L_no2 hH₃L_mon hB₃₀_hom hB₃₁_hom hH₃L_eq' hΦ_hom
  have hΦ_assoc : (B₂₀ * B₃₁ - B₂₁ * B₃₀) * numPolyL =
      (B₂₀ * B₃₁ - B₂₁ * B₃₀) * (A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) * Φ := by
    dsimp only [numPolyL]; ring
  rw [htr_eta, hΦ_assoc, ← hresPoly_eq] at hmap_sum
  exact ⟨ηSum, ωSum, resPoly, hres_sum, hmap_sum, hresPoly_36⟩

private theorem regDvrHelpersBundle_proof : RegDvrHelpersBundle where
  dvr_lift_etaL_comp := @dvr_lift_etaL_comp
  dvr_lift_etaL_gl_equiv := @dvr_lift_etaL_gl_equiv
  dvr_lift_etaL_finish := @dvr_lift_etaL_finish

end RegDvrHelpersProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegDvrHelpersBundle :=
  FptGlobalOneForm.regDvrHelpersBundle_proof
