-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart0
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:49:50.378259+00:00
-- url     : https://prove2.me/submissions/1f3bb407-848d-47ae-910c-dff0bc3ffe38

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_df.hex_3a.Def_HodgeComputerFPT_GlobalOneForm_RegBundleChart0

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegChart0Proof

private lemma mvpoly_euler_id {L : Type*} [CommRing L] {d : ℕ} {P : MvPolynomial (Fin 4) L}
    (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j P = (d : MvPolynomial (Fin 4) L) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have hwt := hP (MvPolynomial.mem_support_iff.mp he)
  have hsum_e : e 0 + e 1 + e 2 + e 3 = d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hwt
    simpa [Fin.sum_univ_four] using hwt
  have hmon : ∀ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial e (P.coeff e)) =
      (e j : MvPolynomial (Fin 4) L) * MvPolynomial.monomial e (P.coeff e) := by
    intro j
    rw [MvPolynomial.pderiv_monomial, mul_comm (MvPolynomial.X j)]
    by_cases hj : e j = 0
    · simp [hj]
    · have hsub : e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
        ext i; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        by_cases hi : j = i
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hsub,
        ← MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_comm (P.coeff e),
        ← MvPolynomial.C_mul_monomial, map_natCast]
  simp_rw [hmon, ← Finset.sum_mul, Fin.sum_univ_four]
  congr 1; rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hsum_e]

private lemma isIntegral_cube_neg_H {K R M : Type*} [CommRing K] [CommRing R] [CommRing M]
    [Algebra K R] [Algebra K M] [Algebra R M] [IsScalarTower K R M]
    (H' : MvPolynomial (Fin 4) K) (z : Fin 5 → M)
    (hzbase : ∀ j : Fin 4, IsIntegral R (z j.castSucc))
    (hcube : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H' = 0) :
    IsIntegral R (z 4) := by
  let S := integralClosure R M
  have hH_mem : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H' ∈ S := by
    have heq : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H' =
        (MvPolynomial.aeval (fun j : Fin 4 => (⟨z j.castSucc, hzbase j⟩ : S)) H').1 := by
      let f : S →ₐ[K] M :=
        { __ := S.val.toRingHom
          commutes' := fun c => by
            change (algebraMap K S c).1 = algebraMap K M c
            rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K R M] }
      have hf : ∀ P : MvPolynomial (Fin 4) K,
          f (MvPolynomial.aeval (fun j : Fin 4 => (⟨z j.castSucc, hzbase j⟩ : S)) P) =
            MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C c => simp [f]
        | add u v hu hv => simp [hu, hv]
        | mul_X u i hu => rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
      exact (hf H').symm
    rw [heq]
    exact (MvPolynomial.aeval (fun j : Fin 4 => (⟨z j.castSucc, hzbase j⟩ : S)) H').2
  have hintS : IsIntegral S (z 4) := by
    by_cases hnt : Nontrivial S
    · refine ⟨Polynomial.X ^ 3 + Polynomial.C ⟨MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H', hH_mem⟩, ?_, ?_⟩
      · refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 3) ?_
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        exact hcube
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have h10S : (1 : S) = 0 := Subsingleton.elim _ _
      have h10M : (1 : M) = 0 := congrArg Subtype.val h10S
      have hz0 : z 4 = 0 := by rw [← mul_one (z 4), h10M, mul_zero]
      rw [hz0]
      exact isIntegral_zero
  exact isIntegral_trans (A := S) (z 4) hintS

private lemma dvr_comp_rhs_omega_pull
    (k_ch : Fin 4)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (UkL : X.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (cL : HodgeComputer.CechDeRham.cechObj sX WL 2 1)
    (hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιL (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)))
    (α : Fin 2 → Fin 32)
    (U_int : (THScheme hH'_hom).Opens)
    (hU_0k : letI := CyclicGradRing.gradedRing hH'_hom
      U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' (idxI (fin32Equiv (α 0)).2) * Z_hom H' k_ch.castSucc))
    (hU_1k : letI := CyclicGradRing.gradedRing hH'_hom
      U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' (idxI (fin32Equiv (α 1)).2) * Z_hom H' k_ch.castSucc))
    (hU_0 : letI := CyclicGradRing.gradedRing hH'_hom
      U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' (idxI (fin32Equiv (α 0)).2) * Z_hom H' (idxK (fin32Equiv (α 0)).2).castSucc))
    (hU_1k0 : letI := CyclicGradRing.gradedRing hH'_hom
      U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' (idxI (fin32Equiv (α 1)).2) * Z_hom H' (idxK (fin32Equiv (α 0)).2).castSucc))
    (hUint_cov : U_int ≤ (cov16 hH'_hom isUnit_six_K hH'_sm).inter (fun m => (fin32Equiv (α m)).2))
    (hV_Uint : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ UkL) α ≤ ιL ⁻¹ᵁ U_int) :
    FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL α =
      HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback hιL hV_Uint) 2
        (omegaSec hH'_hom hP4'_hom (idxI (fin32Equiv (α 0)).2) (idxI (fin32Equiv (α 1)).2) k_ch hU_0k hU_1k) := by
  let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
  let V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ UkL) α
  have hV_WL : V ≤ HodgeComputer.CechDeRham.opensInter WL α := fun _ hx =>
    (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m => (HodgeComputer.CechDeRham.opensInter_le _ α m hx).1
  have hWL_cov_α : HodgeComputer.CechDeRham.opensInter WL α ≤
      ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).inter (fun m => (fin32Equiv (α m)).2) := fun _ hx =>
    (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m => hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx)
  have hcomm : (HodgeComputer.CechDeRham.secRes sX hV_WL).comp (HodgeComputer.CechDeRham.secPullback hιL hWL_cov_α) =
      (HodgeComputer.CechDeRham.secPullback hιL hV_Uint).comp (HodgeComputer.CechDeRham.secRes (sTH hH'_hom) hUint_cov) :=
    AlgHom.ext fun s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply,
        dvr_secRes_secPullback hιL hV_WL hWL_cov_α s,
        dvr_secPullback_secRes hιL hUint_cov hV_Uint s]
  have h1 : FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL α =
      HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback hιL hV_Uint) 2
        (HodgeComputer.CechDeRham.deRhamSecRes (sTH hH'_hom) hUint_cov 2
          (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))) :=
    (congrArg (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hV_WL) 2) (hcL α)).trans
      ((deRhamMap_comp_app _ _ 2 _).trans
        ((congrArg (fun f => HodgeComputer.CechDeRham.deRhamMap f 2 _) hcomm).trans
          (deRhamMap_comp_app _ _ 2 _).symm))
  have hω : HodgeComputer.CechDeRham.deRhamSecRes (sTH hH'_hom) hUint_cov 2
      (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)) =
      omegaSec hH'_hom hP4'_hom (idxI (fin32Equiv (α 0)).2) (idxI (fin32Equiv (α 1)).2) k_ch hU_0k hU_1k :=
    (congrArg (HodgeComputer.CechDeRham.deRhamSecRes (sTH hH'_hom) hUint_cov 2)
      (omegaR_cochain_2_1 hH'_hom hP4'_hom isUnit_six_K hH'_sm (fun m => (fin32Equiv (α m)).2))).trans
    ((omegaSec_res hH'_hom hP4'_hom (idxI (fin32Equiv (α 0)).2) (idxI (fin32Equiv (α 1)).2) (idxK (fin32Equiv (α 0)).2) hUint_cov _ _).trans
      (omegaSec_chart_change hH'_hom hP4'_hom (idxI (fin32Equiv (α 0)).2) (idxI (fin32Equiv (α 1)).2) k_ch (idxK (fin32Equiv (α 0)).2) hU_0k hU_1k hU_0 hU_1k0))
  exact h1.trans (congrArg (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback hιL hV_Uint) 2) hω)

private lemma dvr_comp_rhs_omega_eval
    (k_ch : Fin 4)
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (UkL V : X.Opens) (hV_Uk : V ≤ UkL)
    (hUkL_Zk : letI := CyclicGradRing.gradedRing hH'_hom
      UkL ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' k_ch.castSucc))
    {BkL : Type} [CommRing BkL] [Algebra K BkL] [Algebra LGamma BkL] [IsScalarTower K LGamma BkL]
    (ekL : HodgeComputer.CechDeRham.Sec sX UkL ≃ₐ[K] BkL)
    (zk : Fin 5 → BkL)
    (hRk_eq : dvrRVal M zk = MvPolynomial.aeval (fun j : Fin 4 => zk j.castSucc) P4' * zk 4)
    (hnck_cube : zk 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => zk j.castSucc) H' = 0)
    (hpullk_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hUkL_Zk (secOf hH'_hom k_ch le_rfl f hf) =
        ekL.symm (evalCyclic H' zk hnck_cube f))
    (i₀ i₁ : Fin 5)
    (U : (THScheme hH'_hom).Opens)
    (hU_0k : letI := CyclicGradRing.gradedRing hH'_hom
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' k_ch.castSucc))
    (hU_1k : letI := CyclicGradRing.gradedRing hH'_hom
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' k_ch.castSucc))
    (hV_U : V ≤ ιL ⁻¹ᵁ U)
    (hV_G0 : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' k_ch.castSucc))
    (hV_G1 : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' k_ch.castSucc)) :
    let φ : BkL →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_Uk).comp ekL.symm.toAlgHom
    HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback hιL hV_U) 2
      (omegaSec hH'_hom hP4'_hom i₀ i₁ k_ch hU_0k hU_1k) =
    (-(φ (dvrRVal M zk) *
       HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ k_ch le_rfl) *
       HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ k_ch le_rfl))) •
      ThetaForm (fun s => φ (zk s)) (fun s => KaehlerDifferential.D K _ (φ (zk s))) i₀ i₁ := by
  intro φ
  unfold omegaSec; dsimp only
  rw [HodgeComputer.CechDeRham.deRhamMap_smul (HodgeComputer.CechDeRham.secPullback hιL hV_U) 2,
    deRhamMap_ThetaForm (HodgeComputer.CechDeRham.secPullback hιL hV_U)]
  have hz_pull : ∀ s : Fin 5, HodgeComputer.CechDeRham.secPullback hιL hV_U (zSec hH'_hom k_ch (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch)) s) =
      φ (zk s) := fun s => by
    have hres : zSec hH'_hom k_ch (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch)) s =
        HodgeComputer.CechDeRham.secRes (sTH hH'_hom) (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch)) (secOf hH'_hom k_ch le_rfl (Z_hom H' s) (Z_hom_mem H' s)) :=
      (secOf_res hH'_hom k_ch _ le_rfl _ _).symm
    rw [hres, dvr_secPullback_secRes, ← dvr_secRes_secPullback hιL hV_Uk hUkL_Zk,
      hpullk_secOf (Z_hom H' s) (Z_hom_mem H' s), evalCyclic_Z_hom]; rfl
  have hR_pull : HodgeComputer.CechDeRham.secPullback hιL hV_U (RSec hH'_hom hP4'_hom k_ch (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch))) =
      φ (dvrRVal M zk) := by
    have hres : RSec hH'_hom hP4'_hom k_ch (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch)) =
        HodgeComputer.CechDeRham.secRes (sTH hH'_hom) (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch))
          (secOf hH'_hom k_ch le_rfl (R_hom H' P4') (R_hom_mem H' hP4'_hom)) :=
      (secOf_res hH'_hom k_ch _ le_rfl _ _).symm
    rw [hres, dvr_secPullback_secRes, ← dvr_secRes_secPullback hιL hV_Uk hUkL_Zk,
      hpullk_secOf (R_hom H' P4') (R_hom_mem H' hP4'_hom), evalCyclic_R_hom, ← hRk_eq]; rfl
  have hG0_pull : HodgeComputer.CechDeRham.secPullback hιL hV_U (GInvSec hH'_hom i₀ k_ch hU_0k) =
      HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ k_ch le_rfl) := by
    rw [← GInvSec_res hH'_hom i₀ k_ch hU_0k le_rfl, dvr_secPullback_secRes]
  have hG1_pull : HodgeComputer.CechDeRham.secPullback hιL hV_U (GInvSec hH'_hom i₁ k_ch hU_1k) =
      HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ k_ch le_rfl) := by
    rw [← GInvSec_res hH'_hom i₁ k_ch hU_1k le_rfl, dvr_secPullback_secRes]
  have hzf : (HodgeComputer.CechDeRham.secPullback hιL hV_U) ∘ zSec hH'_hom k_ch (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch)) =
      fun s => φ (zk s) := funext hz_pull
  have hDzf : (HodgeComputer.CechDeRham.kaehlerMap (HodgeComputer.CechDeRham.secPullback hιL hV_U)) ∘
        (fun s => KaehlerDifferential.D K _ (zSec hH'_hom k_ch (hU_0k.trans (basicOpen_gk_le_Z hH'_hom i₀ k_ch)) s)) =
      fun s => KaehlerDifferential.D K _ (φ (zk s)) :=
    funext fun s => by simp only [Function.comp_apply, HodgeComputer.CechDeRham.kaehlerMap_D, hz_pull]
  exact smul_eq_smul_of_eq
    (by rw [map_neg, map_mul, map_mul, hR_pull, hG0_pull, hG1_pull])
    (by rw [hzf, hDzf])

private lemma dvr_comp_integrality
    {D M_fld : Type} [CommRing D] [IsDomain D] [Field M_fld]
    [Algebra K D] [Algebra K M_fld] [Algebra D LGamma]
    [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld] [Algebra LGamma M_fld]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma M_fld]
    [IsScalarTower LGamma LGamma[X] M_fld] [IsScalarTower LGamma LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    (hDL : ∀ p : D[X], algebraMap LGamma[X] M_fld (Polynomial.map (algebraMap D LGamma) p) = algebraMap D[X] M_fld p)
    (hDL_inf : ∀ p : D[X], invPolyToM K LGamma M_fld (Polynomial.map (algebraMap D LGamma) p) = invPolyToM K D M_fld p)
    (M : Matrix (Fin 4) (Fin 4) K)
    {m : ℕ} {H₂D H₃D : MvPolynomial (Fin 4) D}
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
    (u₂ u₃ : M_fld) (hTM_ne : algebraMap LGamma[X] M_fld Polynomial.X ≠ 0)
    (hQ2_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0) :
    let TM : M_fld := algebraMap LGamma[X] M_fld Polynomial.X
    let SM : M_fld := TM⁻¹
    let Q1' := linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)
    let H' := linChangeHom M FptSymbols.genericH
    let z0M : Fin 5 → M_fld := ![1, TM, u₂, u₃, -MvPolynomial.aeval ![1, TM, u₂, u₃] Q1']
    let z1M : Fin 5 → M_fld := ![SM, 1, SM * u₂, SM * u₃, SM ^ 2 * z0M 4]
    (∀ s : Fin 5, IsIntegral D[X] (z0M s)) ∧
    (∀ s : Fin 5, z1M s ∈ P1InfSubalg K D M_fld) ∧
    (z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0) ∧
    (z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0) := by
  intro TM SM Q1' H' z0M z1M
  have hTS_M : TM * SM = 1 := mul_inv_cancel₀ hTM_ne
  have hTM_laurent : TM = algebraMap LGamma[T;T⁻¹] M_fld (LaurentPolynomial.T 1) := by
    rw [← Polynomial.toLaurent_X]
    exact IsScalarTower.algebraMap_apply LGamma[X] LGamma[T;T⁻¹] M_fld Polynomial.X
  have hSM_laurent : SM = algebraMap LGamma[T;T⁻¹] M_fld (LaurentPolynomial.T (-1)) := by
    apply mul_left_cancel₀ hTM_ne
    change TM * SM = TM * algebraMap LGamma[T;T⁻¹] M_fld (LaurentPolynomial.T (-1))
    rw [hTS_M, hTM_laurent, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  have hH'_hom : H'.IsHomogeneous 6 := isHomogeneous_linChangeHom M genericH_isHomogeneous
  have hz0M_base : (fun j : Fin 4 => z0M j.castSucc) = ![1, TM, u₂, u₃] := by
    funext j; fin_cases j <;> rfl
  have hH₂M_0 : MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.map (algebraMap D LGamma) H₂D) = 0 := by
    rw [Ideal.mem_span_pair] at hH₂_mem
    obtain ⟨a, b, hab⟩ := hH₂_mem
    rw [← hab, map_add, map_mul, map_mul, hQ2_M, hh_M, mul_zero, mul_zero, add_zero]
  have hH₃M_0 : MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.map (algebraMap D LGamma) H₃D) = 0 := by
    rw [Ideal.mem_span_pair] at hH₃_mem
    obtain ⟨a, b, hab⟩ := hH₃_mem
    rw [← hab, map_add, map_mul, map_mul, hQ2_M, hh_M, mul_zero, mul_zero, add_zero]
  have hTM_DX : TM = algebraMap D[X] M_fld Polynomial.X := by
    rw [← hDL Polynomial.X, Polynomial.map_X]
  have hSM_Dinf : SM = invPolyToM K D M_fld Polynomial.X := by
    rw [← hDL_inf Polynomial.X, Polynomial.map_X, invPolyToM, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom', FptCech.toLaurentInvAlgHom_X, hSM_laurent]
  have hint_u2_0 : IsIntegral D[X] u₂ := by
    let p : Polynomial D[X] :=
      MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C) ![1, Polynomial.C Polynomial.X, Polynomial.X, 0] H₂D
    have hp_mon : p.Monic := (eval2_homog_monic_deg (R := D) (S := D[X]) Polynomial.C 1 Polynomial.X
      hH₂_hom (idx := 0) hH₂_no3 hH₂_mon).1
    refine ⟨p, hp_mon, ?_⟩
    have hev : Polynomial.eval₂ (algebraMap D[X] M_fld) u₂ p =
        MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.map (algebraMap D LGamma) H₂D) := by
      dsimp only [p]
      conv_lhs => rw [H₂D.as_sum]
      conv_rhs => rw [H₂D.as_sum]
      rw [MvPolynomial.eval₂_sum, ← Polynomial.coe_eval₂RingHom, map_sum, map_sum, map_sum]
      simp only [Polynomial.coe_eval₂RingHom]
      refine Finset.sum_congr rfl fun e he => ?_
      have he3 : e 3 = 0 := hH₂_no3 e he
      rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply, MvPolynomial.map_monomial,
        MvPolynomial.aeval_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        he3, pow_zero, mul_one, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X, one_pow, one_mul, hTM_DX]
      congr 1
      rw [← hDL (Polynomial.C (H₂D.coeff e)), Polynomial.map_C, Polynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply LGamma LGamma[X] M_fld]
    rw [hev, hH₂M_0]
  have hint_u3_0 : IsIntegral D[X] u₃ := by
    let p : Polynomial D[X] :=
      MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C) ![1, Polynomial.C Polynomial.X, 0, Polynomial.X] H₃D
    have hp_mon : p.Monic := (eval2_homog_monic_deg (R := D) (S := D[X]) Polynomial.C 1 Polynomial.X
      hH₃_hom (idx := 1) hH₃_no2 hH₃_mon).1
    refine ⟨p, hp_mon, ?_⟩
    have hev : Polynomial.eval₂ (algebraMap D[X] M_fld) u₃ p =
        MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.map (algebraMap D LGamma) H₃D) := by
      dsimp only [p]
      conv_lhs => rw [H₃D.as_sum]
      conv_rhs => rw [H₃D.as_sum]
      rw [MvPolynomial.eval₂_sum, ← Polynomial.coe_eval₂RingHom, map_sum, map_sum, map_sum]
      simp only [Polynomial.coe_eval₂RingHom]
      refine Finset.sum_congr rfl fun e he => ?_
      have he2 : e 2 = 0 := hH₃_no2 e he
      rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply, MvPolynomial.map_monomial,
        MvPolynomial.aeval_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        he2, pow_zero, mul_one, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X, one_pow, one_mul, hTM_DX]
      congr 1
      rw [← hDL (Polynomial.C (H₃D.coeff e)), Polynomial.map_C, Polynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply LGamma LGamma[X] M_fld]
    rw [hev, hH₃M_0]
  have hz0M_cube : z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0 :=
    (normContact_linChange_identities M z0M (by rw [hz0M_base]; exact hQ2_M)
      (by rw [hz0M_base]; exact hh_M) (by rw [hz0M_base]; rfl)).1
  have hz1M_cube : z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0 := by
    have hsc := aeval_homog_scale (K := K) (AlgHom.id K M_fld) (fun j => z1M j.castSucc) (fun j => z0M j.castSucc) SM
      (fun j => by fin_cases j <;> simp [z0M, z1M, hTS_M, mul_comm SM TM]) hH'_hom
    dsimp only [AlgHom.id_apply] at hsc
    rw [hsc]
    have : z1M 4 ^ 3 = SM ^ 6 * z0M 4 ^ 3 := by change (SM ^ 2 * z0M 4) ^ 3 = _; ring
    rw [this, ← mul_add, hz0M_cube, mul_zero]
  have hint_z0 : ∀ s : Fin 5, IsIntegral D[X] (z0M s) := fun s => by
    have hbase : ∀ j : Fin 4, IsIntegral D[X] (z0M j.castSucc) := fun j => by
      fin_cases j
      · exact isIntegral_one
      · change IsIntegral D[X] TM; rw [hTM_DX]; exact isIntegral_algebraMap
      · exact hint_u2_0
      · exact hint_u3_0
    fin_cases s
    · exact hbase 0
    · exact hbase 1
    · exact hbase 2
    · exact hbase 3
    · exact isIntegral_cube_neg_H H' z0M hbase hz0M_cube
  have hint_z1 : ∀ s : Fin 5, z1M s ∈ P1InfSubalg K D M_fld := by
    let _ : Algebra D[X] M_fld := (invPolyToM K D M_fld).toRingHom.toAlgebra
    have _ : IsScalarTower K D[X] M_fld := IsScalarTower.of_algebraMap_eq fun c =>
      ((invPolyToM K D M_fld).commutes c).symm
    have hH₂M_1 : MvPolynomial.aeval ![SM, 1, SM * u₂, SM * u₃] (MvPolynomial.map (algebraMap D LGamma) H₂D) = 0 := by
      have hsc := aeval_homog_scale (K := LGamma) (AlgHom.id LGamma M_fld) ![SM, 1, SM * u₂, SM * u₃] ![1, TM, u₂, u₃] SM
        (fun j => by fin_cases j <;> simp [hTS_M, mul_comm SM TM]) (hH₂_hom.map (algebraMap D LGamma))
      simpa [hH₂M_0] using hsc
    have hH₃M_1 : MvPolynomial.aeval ![SM, 1, SM * u₂, SM * u₃] (MvPolynomial.map (algebraMap D LGamma) H₃D) = 0 := by
      have hsc := aeval_homog_scale (K := LGamma) (AlgHom.id LGamma M_fld) ![SM, 1, SM * u₂, SM * u₃] ![1, TM, u₂, u₃] SM
        (fun j => by fin_cases j <;> simp [hTS_M, mul_comm SM TM]) (hH₃_hom.map (algebraMap D LGamma))
      simpa [hH₃M_0] using hsc
    have hC_inv : ∀ d : D, invPolyToM K D M_fld (Polynomial.C d) = algebraMap LGamma M_fld (algebraMap D LGamma d) := fun d => by
      rw [← hDL_inf (Polynomial.C d), Polynomial.map_C, invPolyToM, AlgHom.comp_apply,
        IsScalarTower.coe_toAlgHom', FptCech.toLaurentInvAlgHom_C, LaurentPolynomial.C_eq_algebraMap]
      exact (IsScalarTower.algebraMap_apply LGamma LGamma[T;T⁻¹] M_fld (algebraMap D LGamma d)).symm
    have hint_u2_1 : IsIntegral D[X] (SM * u₂) := by
      let p : Polynomial D[X] :=
        MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, 1, Polynomial.X, 0] H₂D
      have hp_mon : p.Monic := (eval2_homog_monic_deg (R := D) (S := D[X]) Polynomial.C Polynomial.X 1
        hH₂_hom (idx := 0) hH₂_no3 hH₂_mon).1
      refine ⟨p, hp_mon, ?_⟩
      have hev : Polynomial.eval₂ (invPolyToM K D M_fld).toRingHom (SM * u₂) p =
          MvPolynomial.aeval ![SM, 1, SM * u₂, SM * u₃] (MvPolynomial.map (algebraMap D LGamma) H₂D) := by
        dsimp only [p]
        conv_lhs => rw [H₂D.as_sum]
        conv_rhs => rw [H₂D.as_sum]
        rw [MvPolynomial.eval₂_sum, ← Polynomial.coe_eval₂RingHom, map_sum, map_sum, map_sum]
        simp only [Polynomial.coe_eval₂RingHom]
        refine Finset.sum_congr rfl fun e he => ?_
        have he3 : e 3 = 0 := hH₂_no3 e he
        rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply, MvPolynomial.map_monomial,
          MvPolynomial.aeval_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, Fin.prod_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons,
          he3, pow_zero, mul_one, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X, one_pow, hSM_Dinf]
        change (invPolyToM K D M_fld) (Polynomial.C (H₂D.coeff e)) *
            ((invPolyToM K D M_fld) Polynomial.X ^ e 0 * ((invPolyToM K D M_fld) Polynomial.X * u₂) ^ e 2) = _
        rw [hC_inv]
      change Polynomial.eval₂ (invPolyToM K D M_fld).toRingHom (SM * u₂) p = 0
      rw [hev, hH₂M_1]
    have hint_u3_1 : IsIntegral D[X] (SM * u₃) := by
      let p : Polynomial D[X] :=
        MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, 1, 0, Polynomial.X] H₃D
      have hp_mon : p.Monic := (eval2_homog_monic_deg (R := D) (S := D[X]) Polynomial.C Polynomial.X 1
        hH₃_hom (idx := 1) hH₃_no2 hH₃_mon).1
      refine ⟨p, hp_mon, ?_⟩
      have hev : Polynomial.eval₂ (invPolyToM K D M_fld).toRingHom (SM * u₃) p =
          MvPolynomial.aeval ![SM, 1, SM * u₂, SM * u₃] (MvPolynomial.map (algebraMap D LGamma) H₃D) := by
        dsimp only [p]
        conv_lhs => rw [H₃D.as_sum]
        conv_rhs => rw [H₃D.as_sum]
        rw [MvPolynomial.eval₂_sum, ← Polynomial.coe_eval₂RingHom, map_sum, map_sum, map_sum]
        simp only [Polynomial.coe_eval₂RingHom]
        refine Finset.sum_congr rfl fun e he => ?_
        have he2 : e 2 = 0 := hH₃_no2 e he
        rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply, MvPolynomial.map_monomial,
          MvPolynomial.aeval_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, Fin.prod_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons,
          he2, pow_zero, mul_one, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X, one_pow, hSM_Dinf]
        change (invPolyToM K D M_fld) (Polynomial.C (H₃D.coeff e)) *
            ((invPolyToM K D M_fld) Polynomial.X ^ e 0 * ((invPolyToM K D M_fld) Polynomial.X * u₃) ^ e 3) = _
        rw [hC_inv]
      change Polynomial.eval₂ (invPolyToM K D M_fld).toRingHom (SM * u₃) p = 0
      rw [hev, hH₃M_1]
    have hbase : ∀ j : Fin 4, IsIntegral D[X] (z1M j.castSucc) := fun j => by
      fin_cases j
      · change IsIntegral D[X] SM; rw [hSM_Dinf]; exact isIntegral_algebraMap
      · exact isIntegral_one
      · exact hint_u2_1
      · exact hint_u3_1
    intro s
    fin_cases s
    · exact hbase 0
    · exact hbase 1
    · exact hbase 2
    · exact hbase 3
    · exact isIntegral_cube_neg_H H' z1M hbase hz1M_cube
  exact ⟨hint_z0, hint_z1, hz0M_cube, hz1M_cube⟩

private lemma dvr_comp_rel_eul_chart0
    {B : Type} [CommRing B] [Algebra K B] [Algebra LGamma B] [IsScalarTower K LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z : Fin 5 → B) (hz0 : z 0 = 1)
    (hQ2 : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4 : z 4 = -MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))) :
    let dt := KaehlerDifferential.D K B (algebraMap LGamma B tParamL)
    let ω : Fin 5 → KaehlerDifferential K B := fun s => KaehlerDifferential.D K B (z s)
    let MR1 := M.map (algebraMap K R1)
    (dvrDtQ M z • dt + dvrDQ M z 1 • ω 1 + dvrDQ M z 2 • ω 2 + dvrDQ M z 3 • ω 3 = 0) ∧
    (dvrDth M z • dt + dvrDh M z 1 • ω 1 + dvrDh M z 2 • ω 2 + dvrDh M z 3 • ω 3 = 0) ∧
    (ω 4 = -(dvrDtq M z • dt + dvrDq M z 1 • ω 1 + dvrDq M z 2 • ω 2 + dvrDq M z 3 • ω 3)) ∧
    (dvrDQ M z 0 = -(z 1 * dvrDQ M z 1 + z 2 * dvrDQ M z 2 + z 3 * dvrDQ M z 3)) ∧
    (dvrDh M z 0 = -(z 1 * dvrDh M z 1 + z 2 * dvrDh M z 2 + z 3 * dvrDh M z 3)) ∧
    (dvrDq M z 0 = -(z 1 * dvrDq M z 1 + z 2 * dvrDq M z 2 + z 3 * dvrDq M z 3 + 2 * z 4)) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 0 2) * (3 * dvrEvR1 z (linChangeHom MR1 Q1_R1) ^ 2) +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 0 3) * dvrEvR1 z (linChangeHom MR1 g2_R1) = 1) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 2) * (3 * dvrEvR1 z (linChangeHom MR1 Q1_R1) ^ 2) +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 3) * dvrEvR1 z (linChangeHom MR1 g2_R1) = z 1 ^ 37) := by
  intro dt ω MR1
  let ML := M.map (algebraMap K LGamma)
  have hQ2_map := dvr_Q2_R1_map M
  have hh_map := dvr_h_R1_map M
  have hQ1_map := dvr_Q1_R1_map M
  have hpd_Q2 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q2_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML Q2_L) := fun k => by rw [← hQ2_map, MvPolynomial.pderiv_map]
  have hpd_h : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 h_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML h_L) := fun k => by rw [← hh_map, MvPolynomial.pderiv_map]
  have hpd_Q1 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q1_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) := fun k => by
    rw [← hQ1_map, MvPolynomial.pderiv_map]
  have hω0 : KaehlerDifferential.D K B (z 0) = 0 := by rw [hz0]; exact Derivation.map_one_eq_zero _
  have heul0 : ∀ a b c d : B, a + b + c + d = 0 → a = -(b + c + d) := fun a b c d h => by
    linear_combination h
  have heul0_q : ∀ a b c d w : B, a + b + c + d = 2 * (-w) → a = -(b + c + d + 2 * w) := fun a b c d w h => by
    linear_combination h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD := kaehler_D_aeval_r1ToLGamma (fun j : Fin 4 => z j.castSucc) (linChangeHom MR1 Q2_R1)
    rw [hQ2_map, hQ2, map_zero, Fin.sum_univ_four] at hD
    simp only [Fin.castSucc_zero, hω0, smul_zero, zero_add] at hD
    rw [← add_assoc, ← add_assoc] at hD
    change dvrDtQ M z • dt + dvrDQ M z (1 : Fin 4).castSucc • ω (1 : Fin 4).castSucc +
      dvrDQ M z (2 : Fin 4).castSucc • ω (2 : Fin 4).castSucc +
      dvrDQ M z (3 : Fin 4).castSucc • ω (3 : Fin 4).castSucc = 0
    rw [dvrDQ_castSucc, dvrDQ_castSucc, dvrDQ_castSucc]
    exact hD.symm
  · have hD := kaehler_D_aeval_r1ToLGamma (fun j : Fin 4 => z j.castSucc) (linChangeHom MR1 h_R1)
    rw [hh_map, hh, map_zero, Fin.sum_univ_four] at hD
    simp only [Fin.castSucc_zero, hω0, smul_zero, zero_add] at hD
    rw [← add_assoc, ← add_assoc] at hD
    change dvrDth M z • dt + dvrDh M z (1 : Fin 4).castSucc • ω (1 : Fin 4).castSucc +
      dvrDh M z (2 : Fin 4).castSucc • ω (2 : Fin 4).castSucc +
      dvrDh M z (3 : Fin 4).castSucc • ω (3 : Fin 4).castSucc = 0
    rw [dvrDh_castSucc, dvrDh_castSucc, dvrDh_castSucc]
    exact hD.symm
  · have hD := kaehler_D_aeval_r1ToLGamma (fun j : Fin 4 => z j.castSucc) (linChangeHom MR1 Q1_R1)
    rw [hQ1_map, Fin.sum_univ_four] at hD
    simp only [Fin.castSucc_zero, hω0, smul_zero, zero_add] at hD
    rw [← add_assoc, ← add_assoc] at hD
    change KaehlerDifferential.D K B (z 4) =
      -(dvrDtq M z • dt + dvrDq M z (1 : Fin 4).castSucc • ω (1 : Fin 4).castSucc +
        dvrDq M z (2 : Fin 4).castSucc • ω (2 : Fin 4).castSucc +
        dvrDq M z (3 : Fin 4).castSucc • ω (3 : Fin 4).castSucc)
    rw [hz4, map_neg, hD, dvrDq_castSucc, dvrDq_castSucc, dvrDq_castSucc]
    rfl
  · have hQ2_hom : Q2_L.IsHomogeneous 2 := polyQ2_isHomogeneous _
    have he := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc))
      (mvpoly_euler_id (isHomogeneous_linChangeHom ML hQ2_hom))
    rw [map_sum, map_mul, hQ2, mul_zero, Fin.sum_univ_four] at he
    simp only [map_mul, MvPolynomial.aeval_X, ← hpd_Q2] at he
    change dvrDQ M z (0 : Fin 4).castSucc = -(z 1 * dvrDQ M z (1 : Fin 4).castSucc +
      z 2 * dvrDQ M z (2 : Fin 4).castSucc + z 3 * dvrDQ M z (3 : Fin 4).castSucc)
    rw [dvrDQ_castSucc, dvrDQ_castSucc, dvrDQ_castSucc, dvrDQ_castSucc]
    rw [show z (0 : Fin 4).castSucc = 1 from hz0, one_mul] at he
    exact heul0 _ _ _ _ he
  · have hh_hom : h_L.IsHomogeneous 3 := polyCurveH_isHomogeneous _
    have he := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc))
      (mvpoly_euler_id (isHomogeneous_linChangeHom ML hh_hom))
    rw [map_sum, map_mul, hh, mul_zero, Fin.sum_univ_four] at he
    simp only [map_mul, MvPolynomial.aeval_X, ← hpd_h] at he
    change dvrDh M z (0 : Fin 4).castSucc = -(z 1 * dvrDh M z (1 : Fin 4).castSucc +
      z 2 * dvrDh M z (2 : Fin 4).castSucc + z 3 * dvrDh M z (3 : Fin 4).castSucc)
    rw [dvrDh_castSucc, dvrDh_castSucc, dvrDh_castSucc, dvrDh_castSucc]
    rw [show z (0 : Fin 4).castSucc = 1 from hz0, one_mul] at he
    exact heul0 _ _ _ _ he
  · have hQ1_hom : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous _
    have he := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc))
      (mvpoly_euler_id (isHomogeneous_linChangeHom ML (hQ1_hom.map r1ToLGamma)))
    rw [map_sum, map_mul, Fin.sum_univ_four] at he
    simp only [map_mul, MvPolynomial.aeval_X, map_natCast, ← hpd_Q1] at he
    change dvrDq M z (0 : Fin 4).castSucc = -(z 1 * dvrDq M z (1 : Fin 4).castSucc +
      z 2 * dvrDq M z (2 : Fin 4).castSucc + z 3 * dvrDq M z (3 : Fin 4).castSucc + 2 * z 4)
    rw [dvrDq_castSucc, dvrDq_castSucc, dvrDq_castSucc, dvrDq_castSucc]
    rw [show z (0 : Fin 4).castSucc = 1 from hz0, one_mul] at he
    have hz4' : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
        (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) = -z 4 := by
      rw [hz4, neg_neg]
    rw [hz4'] at he
    exact heul0_q _ _ _ _ _ he
  · have h1 := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)) (hA'_eq 0)
    rw [map_pow, MvPolynomial.aeval_X, show z (0 : Fin 4).castSucc = 1 from hz0, one_pow, map_sum, Fin.sum_univ_four] at h1
    simp only [map_mul, dvr_Art_map M, hQ2, hh, mul_zero, zero_add, map_pow, Algebra.smul_def] at h1
    simpa only [dvrEvR1, MR1, hQ1_map, map_ofNat] using h1.symm
  · have h1 := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)) (hA'_eq 1)
    rw [map_pow, MvPolynomial.aeval_X, show z (1 : Fin 4).castSucc = z 1 from rfl, map_sum, Fin.sum_univ_four] at h1
    simp only [map_mul, dvr_Art_map M, hQ2, hh, mul_zero, zero_add, map_pow, Algebra.smul_def] at h1
    simpa only [dvrEvR1, MR1, hQ1_map, map_ofNat] using h1.symm

private lemma dvr_comp_rel_eul_chart1
    {B : Type} [CommRing B] [Algebra K B] [Algebra LGamma B] [IsScalarTower K LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z : Fin 5 → B) (hz1 : z 1 = 1)
    (hQ2 : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4 : z 4 = -MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))) :
    let dt := KaehlerDifferential.D K B (algebraMap LGamma B tParamL)
    let ω : Fin 5 → KaehlerDifferential K B := fun s => KaehlerDifferential.D K B (z s)
    let MR1 := M.map (algebraMap K R1)
    (dvrDtQ M z • dt + dvrDQ M z 0 • ω 0 + dvrDQ M z 2 • ω 2 + dvrDQ M z 3 • ω 3 = 0) ∧
    (dvrDth M z • dt + dvrDh M z 0 • ω 0 + dvrDh M z 2 • ω 2 + dvrDh M z 3 • ω 3 = 0) ∧
    (ω 4 = -(dvrDtq M z • dt + dvrDq M z 0 • ω 0 + dvrDq M z 2 • ω 2 + dvrDq M z 3 • ω 3)) ∧
    (dvrDQ M z 1 = -(z 0 * dvrDQ M z 0 + z 2 * dvrDQ M z 2 + z 3 * dvrDQ M z 3)) ∧
    (dvrDh M z 1 = -(z 0 * dvrDh M z 0 + z 2 * dvrDh M z 2 + z 3 * dvrDh M z 3)) ∧
    (dvrDq M z 1 = -(z 0 * dvrDq M z 0 + z 2 * dvrDq M z 2 + z 3 * dvrDq M z 3 + 2 * z 4)) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 2) * (3 * dvrEvR1 z (linChangeHom MR1 Q1_R1) ^ 2) +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 3) * dvrEvR1 z (linChangeHom MR1 g2_R1) = 1) := by
  intro dt ω MR1
  let ML := M.map (algebraMap K LGamma)
  have hQ2_map := dvr_Q2_R1_map M
  have hh_map := dvr_h_R1_map M
  have hQ1_map := dvr_Q1_R1_map M
  have hpd_Q2 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q2_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML Q2_L) := fun k => by rw [← hQ2_map, MvPolynomial.pderiv_map]
  have hpd_h : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 h_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML h_L) := fun k => by rw [← hh_map, MvPolynomial.pderiv_map]
  have hpd_Q1 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q1_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) := fun k => by
    rw [← hQ1_map, MvPolynomial.pderiv_map]
  have hω1 : KaehlerDifferential.D K B (z 1) = 0 := by rw [hz1]; exact Derivation.map_one_eq_zero _
  have heul1 : ∀ a b c d : B, a + b + c + d = 0 → b = -(a + c + d) := fun a b c d h => by
    linear_combination h
  have heul1_q : ∀ a b c d w : B, a + b + c + d = 2 * (-w) → b = -(a + c + d + 2 * w) := fun a b c d w h => by
    linear_combination h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD := kaehler_D_aeval_r1ToLGamma (fun j : Fin 4 => z j.castSucc) (linChangeHom MR1 Q2_R1)
    rw [hQ2_map, hQ2, map_zero, Fin.sum_univ_four] at hD
    simp only [Fin.castSucc_one, hω1, smul_zero, add_zero] at hD
    rw [← add_assoc, ← add_assoc] at hD
    change dvrDtQ M z • dt + dvrDQ M z (0 : Fin 4).castSucc • ω (0 : Fin 4).castSucc +
      dvrDQ M z (2 : Fin 4).castSucc • ω (2 : Fin 4).castSucc +
      dvrDQ M z (3 : Fin 4).castSucc • ω (3 : Fin 4).castSucc = 0
    rw [dvrDQ_castSucc, dvrDQ_castSucc, dvrDQ_castSucc]
    exact hD.symm
  · have hD := kaehler_D_aeval_r1ToLGamma (fun j : Fin 4 => z j.castSucc) (linChangeHom MR1 h_R1)
    rw [hh_map, hh, map_zero, Fin.sum_univ_four] at hD
    simp only [Fin.castSucc_one, hω1, smul_zero, add_zero] at hD
    rw [← add_assoc, ← add_assoc] at hD
    change dvrDth M z • dt + dvrDh M z (0 : Fin 4).castSucc • ω (0 : Fin 4).castSucc +
      dvrDh M z (2 : Fin 4).castSucc • ω (2 : Fin 4).castSucc +
      dvrDh M z (3 : Fin 4).castSucc • ω (3 : Fin 4).castSucc = 0
    rw [dvrDh_castSucc, dvrDh_castSucc, dvrDh_castSucc]
    exact hD.symm
  · have hD := kaehler_D_aeval_r1ToLGamma (fun j : Fin 4 => z j.castSucc) (linChangeHom MR1 Q1_R1)
    rw [hQ1_map, Fin.sum_univ_four] at hD
    simp only [Fin.castSucc_one, hω1, smul_zero, add_zero] at hD
    rw [← add_assoc, ← add_assoc] at hD
    change KaehlerDifferential.D K B (z 4) =
      -(dvrDtq M z • dt + dvrDq M z (0 : Fin 4).castSucc • ω (0 : Fin 4).castSucc +
        dvrDq M z (2 : Fin 4).castSucc • ω (2 : Fin 4).castSucc +
        dvrDq M z (3 : Fin 4).castSucc • ω (3 : Fin 4).castSucc)
    rw [hz4, map_neg, hD, dvrDq_castSucc, dvrDq_castSucc, dvrDq_castSucc]
    rfl
  · have hQ2_hom : Q2_L.IsHomogeneous 2 := polyQ2_isHomogeneous _
    have he := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc))
      (mvpoly_euler_id (isHomogeneous_linChangeHom ML hQ2_hom))
    rw [map_sum, map_mul, hQ2, mul_zero, Fin.sum_univ_four] at he
    simp only [map_mul, MvPolynomial.aeval_X, ← hpd_Q2] at he
    change dvrDQ M z (1 : Fin 4).castSucc = -(z 0 * dvrDQ M z (0 : Fin 4).castSucc +
      z 2 * dvrDQ M z (2 : Fin 4).castSucc + z 3 * dvrDQ M z (3 : Fin 4).castSucc)
    rw [dvrDQ_castSucc, dvrDQ_castSucc, dvrDQ_castSucc, dvrDQ_castSucc]
    rw [show z (1 : Fin 4).castSucc = 1 from hz1, one_mul] at he
    exact heul1 _ _ _ _ he
  · have hh_hom : h_L.IsHomogeneous 3 := polyCurveH_isHomogeneous _
    have he := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc))
      (mvpoly_euler_id (isHomogeneous_linChangeHom ML hh_hom))
    rw [map_sum, map_mul, hh, mul_zero, Fin.sum_univ_four] at he
    simp only [map_mul, MvPolynomial.aeval_X, ← hpd_h] at he
    change dvrDh M z (1 : Fin 4).castSucc = -(z 0 * dvrDh M z (0 : Fin 4).castSucc +
      z 2 * dvrDh M z (2 : Fin 4).castSucc + z 3 * dvrDh M z (3 : Fin 4).castSucc)
    rw [dvrDh_castSucc, dvrDh_castSucc, dvrDh_castSucc, dvrDh_castSucc]
    rw [show z (1 : Fin 4).castSucc = 1 from hz1, one_mul] at he
    exact heul1 _ _ _ _ he
  · have hQ1_hom : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous _
    have he := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc))
      (mvpoly_euler_id (isHomogeneous_linChangeHom ML (hQ1_hom.map r1ToLGamma)))
    rw [map_sum, map_mul, Fin.sum_univ_four] at he
    simp only [map_mul, MvPolynomial.aeval_X, map_natCast, ← hpd_Q1] at he
    change dvrDq M z (1 : Fin 4).castSucc = -(z 0 * dvrDq M z (0 : Fin 4).castSucc +
      z 2 * dvrDq M z (2 : Fin 4).castSucc + z 3 * dvrDq M z (3 : Fin 4).castSucc + 2 * z 4)
    rw [dvrDq_castSucc, dvrDq_castSucc, dvrDq_castSucc, dvrDq_castSucc]
    rw [show z (1 : Fin 4).castSucc = 1 from hz1, one_mul] at he
    have hz4' : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
        (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) = -z 4 := by
      rw [hz4, neg_neg]
    rw [hz4'] at he
    exact heul1_q _ _ _ _ _ he
  · have h1 := congrArg (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)) (hA'_eq 1)
    rw [map_pow, MvPolynomial.aeval_X, show z (1 : Fin 4).castSucc = 1 from hz1, one_pow, map_sum, Fin.sum_univ_four] at h1
    simp only [map_mul, dvr_Art_map M, hQ2, hh, mul_zero, zero_add, map_pow, Algebra.smul_def] at h1
    simpa only [dvrEvR1, MR1, hQ1_map, map_ofNat] using h1.symm

private lemma dvr_comp_hb0_rhs
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U0L : X.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hVr_G0 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 0))
    {B0L : Type} [CommRing B0L] [Algebra K B0L] [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (z0B0L : Fin 5 → B0L)
    (hR0_eq : dvrRVal M z0B0L = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4' * z0B0L 4)
    (hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0)
    (hpull0_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
        e0L.symm (evalCyclic H' z0B0L hnc0_cube f))
    (cL : HodgeComputer.CechDeRham.cechObj sX WL 2 1)
    (hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιL (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)))
    (α : Fin 2 → Fin 32) :
    let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
    let r₀ := α 0; let r₁ := α 1
    let i₀ := idxI (fin32Equiv r₀).2; let i₁ := idxI (fin32Equiv r₁).2
    let V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α
    let hV_U0 : V ≤ U0L := (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
    let hV_G0 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 0) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G0 r₀)
    let hV_G1 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 0) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 1).trans (hVr_G0 r₁)
    let φ : B0L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_U0).comp e0L.symm.toAlgHom
    let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ 0 le_rfl)
    let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ 0 le_rfl)
    FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL α =
      (-(φ (dvrRVal M z0B0L) * Ginv0 * Ginv1)) •
        ThetaForm (fun s => φ (z0B0L s)) (fun s => KaehlerDifferential.D K _ (φ (z0B0L s))) i₀ i₁ := by
  intro inst r₀ r₁ i₀ i₁ V hV_U0 hV_G0 hV_G1 φ Ginv0 Ginv1
  let cov := cov16 hH'_hom isUnit_six_K hH'_sm
  set a₀ := (fin32Equiv r₀).2; set a₁ := (fin32Equiv r₁).2; set k₀ := idxK a₀
  let U_int : (THScheme hH'_hom).Opens :=
    cov.open_ a₀ ⊓ cov.open_ a₁ ⊓ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0)
  have hU_0 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' k₀.castSucc) :=
    inf_le_left.trans inf_le_left
  have hU_1 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' (idxK a₁).castSucc) :=
    inf_le_left.trans inf_le_right
  have hU_Z0 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0) := inf_le_right
  have hU_1k0 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' k₀.castSucc) :=
    le_basicOpen_gk_of_le hH'_hom i₁ k₀ (idxK a₁) hU_1 (hU_0.trans (basicOpen_gk_le_Z hH'_hom i₀ k₀))
  have hU_00 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 0) :=
    le_basicOpen_gk_of_le hH'_hom i₀ 0 k₀ hU_0 hU_Z0
  have hU_10 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 0) :=
    le_basicOpen_gk_of_le hH'_hom i₁ 0 (idxK a₁) hU_1 hU_Z0
  have hV_Uint : V ≤ ιL ⁻¹ᵁ U_int := fun x hx =>
    ⟨⟨hWL_cov r₀ ((HodgeComputer.CechDeRham.opensInter_le _ α 0 hx).1),
      hWL_cov r₁ ((HodgeComputer.CechDeRham.opensInter_le _ α 1 hx).1)⟩,
      hU0L_Z0 (hV_U0 hx)⟩
  have hUint_cov : U_int ≤ (cov16 hH'_hom isUnit_six_K hH'_sm).inter (fun m => (fin32Equiv (α m)).2) := fun x hx =>
    (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m => by fin_cases m; exact hx.1.1; exact hx.1.2
  exact (dvr_comp_rhs_omega_pull 0 hH'_sm ιL hιL WL U0L hWL_cov cL hcL α U_int hU_00 hU_10 hU_0 hU_1k0 hUint_cov hV_Uint).trans
    (dvr_comp_rhs_omega_eval 0 M ιL hιL U0L V hV_U0 hU0L_Z0 e0L z0B0L hR0_eq hnc0_cube hpull0_secOf i₀ i₁ U_int hU_00 hU_10 hV_Uint hV_G0 hV_G1)

private lemma dvr_comp_hb0_ring
    {B0L S : Type} [CommRing B0L] [CommRing S] [Algebra K B0L] [Algebra K S]
    [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z0B0L : Fin 5 → B0L) (hz0_0 : z0B0L 0 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hnc0_dt : dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDtQ M z0B0L +
      (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDth M z0B0L +
      (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDtq M z0B0L = 0)
    (c23_0 c31_0 c12_0 : B0L)
    (hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (φ : B0L →ₐ[K] S) (i₀ i₁ : Fin 5) (G₀ G₁ Ginv0 Ginv1 : S)
    (hG0 : G₀ = φ (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1)) * φ (dvrDQ M z0B0L i₀) +
      φ (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) - dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) *
        φ (dvrDh M z0B0L i₀) +
      φ (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * φ (dvrDq M z0B0L i₀))
    (hG1 : G₁ = φ (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1)) * φ (dvrDQ M z0B0L i₁) +
      φ (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) - dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) *
        φ (dvrDh M z0B0L i₁) +
      φ (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * φ (dvrDq M z0B0L i₁))
    (hinv_G0 : Ginv0 * G₀ = 1) (hinv_G1 : Ginv1 * G₁ = 1) :
    (-(φ (dvrRVal M z0B0L) * Ginv1 * φ (dvrBVec M A' 0 z0B0L i₁))) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) -
    (-(φ (dvrRVal M z0B0L) * Ginv0 * φ (dvrBVec M A' 0 z0B0L i₀))) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) =
      (-(φ (dvrRVal M z0B0L) * Ginv0 * Ginv1)) •
        ThetaForm (fun s => φ (z0B0L s)) (fun s => KaehlerDifferential.D K _ (φ (z0B0L s))) i₀ i₁ := by
  let MR1 := M.map (algebraMap K R1)
  obtain ⟨hQ_rel_0, hh_rel_0, hq_rel_0, hQ_eul_0, hh_eul_0, hq_eul_0, ha_B0L, _⟩ :=
    dvr_comp_rel_eul_chart0 M A' hA'_eq z0B0L hz0_0 hQ2_B0L hh_B0L hz4_B0L
  apply Subtype.ext
  rw [Submodule.coe_sub, SetLike.val_smul, SetLike.val_smul, SetLike.val_smul]
  have hμ_val : (HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)).1 =
      -(φ c23_0 • (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (algebraMap LGamma B0L tParamL))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (z0B0L 1))))) -
      φ c31_0 • (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (algebraMap LGamma B0L tParamL))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (z0B0L 2)))) -
      φ c12_0 • (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (algebraMap LGamma B0L tParamL))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (z0B0L 3)))) := by
    rw [HodgeComputer.CechDeRham.deRhamMap_coe]
    simp only [dvrMu0, map_sub, map_neg, deRhamAlgMap_smul_app, map_mul, HodgeComputer.CechDeRham.deRhamAlgMap_ι,
      HodgeComputer.CechDeRham.kaehlerMap_D]
  rw [hμ_val]
  have hc := thetaForm_coboundary_chart0
    (KaehlerDifferential.D K _ (φ (algebraMap LGamma B0L tParamL)))
    (fun s => φ (z0B0L s)) (fun s => KaehlerDifferential.D K _ (φ (z0B0L s)))
    (by rw [hz0_0, map_one])
    (by rw [hz0_0, map_one, Derivation.map_one_eq_zero])
    (φ (dvrDtQ M z0B0L)) (φ (dvrDth M z0B0L)) (φ (dvrDtq M z0B0L))
    (fun s => φ (dvrDQ M z0B0L s)) (fun s => φ (dvrDh M z0B0L s)) (fun s => φ (dvrDq M z0B0L s))
    (map_zero _) (map_zero _) (map_one _)
    (by simpa [map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using congrArg (HodgeComputer.CechDeRham.kaehlerMap φ) hQ_rel_0)
    (by simpa [map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using congrArg (HodgeComputer.CechDeRham.kaehlerMap φ) hh_rel_0)
    (by simpa [map_neg, map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using congrArg (HodgeComputer.CechDeRham.kaehlerMap φ) hq_rel_0)
    (by simpa [map_neg, map_add, map_mul] using congrArg φ hQ_eul_0)
    (by simpa [map_neg, map_add, map_mul] using congrArg φ hh_eul_0)
    (by simpa [map_neg, map_add, map_mul, map_ofNat] using congrArg φ hq_eul_0)
    (φ c23_0) (φ c31_0) (φ c12_0)
    (by simpa [map_add, map_mul, map_sub, map_one] using congrArg φ hunit_0)
    (φ (dvrEvR1 z0B0L (linChangeHom MR1 g2_R1)))
    (φ (dvrEvR1 z0B0L (linChangeHom MR1 A_R1) - dvrEvR1 z0B0L (linChangeHom MR1 B_R1)))
    (φ (3 * dvrEvR1 z0B0L (linChangeHom MR1 Q1_R1) ^ 2))
    (φ (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2)))
    (φ (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3)))
    (φ (dvrRVal M z0B0L))
    (by simpa [map_add, map_mul, map_one] using congrArg φ ha_B0L)
    (by simpa [map_add, map_mul, map_zero] using congrArg φ hnc0_dt)
    i₀ i₁ G₀ G₁ Ginv0 Ginv1 hG0 hG1 hinv_G0 hinv_G1
  have hB_eq : ∀ s : Fin 5, φ (dvrBVec M A' 0 z0B0L s) =
      φ (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2)) *
        (φ (dvrDtQ M z0B0L) * φ (dvrDh M z0B0L s) - φ (dvrDth M z0B0L) * φ (dvrDQ M z0B0L s)) +
      φ (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3)) *
        (φ (dvrDth M z0B0L) * φ (dvrDq M z0B0L s) - φ (dvrDtq M z0B0L) * φ (dvrDh M z0B0L s)) := fun s => by
    simp only [dvrBVec, map_add, map_mul, map_sub]
  rw [hB_eq i₀, hB_eq i₁]
  exact hc.symm

private lemma cechDiff_fin2_sub_chart0 {M : Type*} [AddCommGroup M] (f : Fin 2 → M) :
    (∑ m : Fin 2, (-1 : ℤ) ^ m.1 • f m) = f 0 - f 1 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]

private lemma dvr_comp_b0_face
    {H' : MvPolynomial (Fin 4) K} {hH'_hom : H'.IsHomogeneous 6}
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    {V W U0L : X.Opens} (hVW : V ≤ W) (hWU0 : W ≤ U0L) (hVU0 : V ≤ U0L)
    {B0L : Type} [CommRing B0L] [Algebra K B0L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (i : Fin 5)
    (hW_G : letI := CyclicGradRing.gradedRing hH'_hom
      W ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0))
    (hV_G : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0))
    (rVal bVal : B0L) (μ : HodgeComputer.CechDeRham.deRhamModule K B0L 2) :
    let resW := HodgeComputer.CechDeRham.secRes sX hWU0
    let resV := HodgeComputer.CechDeRham.secRes sX hVU0
    let φ : B0L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := resV.comp e0L.symm.toAlgHom
    HodgeComputer.CechDeRham.deRhamSecRes sX hVW 2
      ((-(resW (e0L.symm rVal) *
        HodgeComputer.CechDeRham.secPullback hιL hW_G (GInvSec hH'_hom i 0 le_rfl) *
        resW (e0L.symm bVal))) •
        HodgeComputer.CechDeRham.deRhamMap (resW.comp e0L.symm.toAlgHom) 2 μ) =
    (-(φ rVal * HodgeComputer.CechDeRham.secPullback hιL hV_G (GInvSec hH'_hom i 0 le_rfl) * φ bVal)) •
      HodgeComputer.CechDeRham.deRhamMap φ 2 μ := by
  intro resW resV φ
  change HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hVW) 2 _ = _
  rw [HodgeComputer.CechDeRham.deRhamMap_smul, deRhamMap_comp_app]
  exact deRham_smul_congr
    (by simp only [resW, map_neg, map_mul, dvr_secRes_secPullback, dvr_secRes_comp_apply]; rfl)
    (AlgHom.ext fun x => dvr_secRes_comp_apply sX hVW hWU0 (e0L.symm x))

private lemma dvr_comp_hG_eq_chart0
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' : MvPolynomial (Fin 4) K}
    {B0L S : Type} [CommRing B0L] [CommRing S] [Algebra K B0L] [Algebra K S]
    [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    (z0B0L : Fin 5 → B0L)
    (hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0)
    (hnc0_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z0B0L k.castSucc +
      (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z0B0L k.castSucc +
      (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z0B0L k.castSucc)
    (hnc0_3z4 : 3 * z0B0L 4 ^ 2 = 3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2)
    (φ : B0L →ₐ[K] S) (s : Fin 5) :
    φ (evalCyclic H' z0B0L hnc0_cube (G_hom H' s)) =
      φ (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1)) * φ (dvrDQ M z0B0L s) +
      φ (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * φ (dvrDh M z0B0L s) +
      φ (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * φ (dvrDq M z0B0L s) := by
  refine Fin.lastCases ?_ (fun k => ?_) s
  · rw [show Fin.last 4 = (4 : Fin 5) from rfl, evalCyclic_G_hom_last, hnc0_3z4,
      show (4 : Fin 5) = Fin.last 4 from rfl, dvrDQ_last, dvrDh_last, dvrDq_last]
    simp
  · rw [evalCyclic_G_hom_castSucc, hnc0_dH k]
    simp only [map_add, map_mul]

private lemma dvr_comp_hinv_G_chart0
    {H' : MvPolynomial (Fin 4) K} {hH'_hom : H'.IsHomogeneous 6}
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    {U0L V : X.Opens} (hV_U0 : V ≤ U0L)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    {B0L : Type} [CommRing B0L] [Algebra K B0L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (z0B0L : Fin 5 → B0L)
    (hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0)
    (hpull0_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
        e0L.symm (evalCyclic H' z0B0L hnc0_cube f))
    (i : Fin 5)
    (hV_G : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0)) :
    let φ : B0L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V :=
      (HodgeComputer.CechDeRham.secRes sX hV_U0).comp e0L.symm.toAlgHom
    HodgeComputer.CechDeRham.secPullback hιL hV_G (GInvSec hH'_hom i 0 le_rfl) *
      φ (evalCyclic H' z0B0L hnc0_cube (G_hom H' i)) = 1 := by
  intro φ
  have hG := congrArg (HodgeComputer.CechDeRham.secPullback hιL hV_G) (GInvSec_mul_GSec hH'_hom i 0 le_rfl)
  rw [map_mul, map_one] at hG
  have hGsec : HodgeComputer.CechDeRham.secPullback hιL hV_G (GSec hH'_hom 0 (basicOpen_gk_le_Z hH'_hom i 0) i) =
      φ (evalCyclic H' z0B0L hnc0_cube (G_hom H' i)) := by
    have hres : GSec hH'_hom 0 (basicOpen_gk_le_Z hH'_hom i 0) i =
        HodgeComputer.CechDeRham.secRes (sTH hH'_hom) (basicOpen_gk_le_Z hH'_hom i 0)
          (secOf hH'_hom 0 le_rfl (G_hom H' i) (G_hom_mem hH'_hom i)) :=
      (secOf_res hH'_hom 0 _ le_rfl _ _).symm
    rw [hres, dvr_secPullback_secRes, ← dvr_secRes_secPullback hιL hV_U0 hU0L_Z0,
      hpull0_secOf (G_hom H' i) (G_hom_mem hH'_hom i)]; rfl
  rwa [hGsec] at hG

private lemma dvr_comp_hb0_lhs
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' : MvPolynomial (Fin 4) K} {hH'_hom : H'.IsHomogeneous 6}
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U0L : X.Opens)
    (hVr_G0 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 0))
    {B0L : Type} [CommRing B0L] [Algebra K B0L] [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (z0B0L : Fin 5 → B0L) (c23_0 c31_0 c12_0 : B0L)
    (α : Fin 2 → Fin 32) :
    let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
    let b₀ : HodgeComputer.CechDeRham.cechObj sX (fun r => WL r ⊓ U0L) 2 0 := fun β =>
      let r := β 0
      let i := idxI (fin32Equiv r).2
      let hle : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) β ≤ U0L :=
        (HodgeComputer.CechDeRham.opensInter_le _ β 0).trans inf_le_right
      let hleG : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) β ≤
            ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0) :=
        (HodgeComputer.CechDeRham.opensInter_le _ β 0).trans (hVr_G0 r)
      let res0 := HodgeComputer.CechDeRham.secRes sX hle
      let Ginv := HodgeComputer.CechDeRham.secPullback hιL hleG (GInvSec hH'_hom i 0 le_rfl)
      (-(res0 (e0L.symm (dvrRVal M z0B0L)) * Ginv * res0 (e0L.symm (dvrBVec M A' 0 z0B0L i)))) •
        HodgeComputer.CechDeRham.deRhamMap (res0.comp e0L.symm.toAlgHom) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)
    let r₀ := α 0; let r₁ := α 1
    let i₀ := idxI (fin32Equiv r₀).2; let i₁ := idxI (fin32Equiv r₁).2
    let V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α
    let hV_U0 : V ≤ U0L := (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
    let hV_G0 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 0) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G0 r₀)
    let hV_G1 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 0) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 1).trans (hVr_G0 r₁)
    let φ : B0L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_U0).comp e0L.symm.toAlgHom
    let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ 0 le_rfl)
    let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ 0 le_rfl)
    HodgeComputer.CechDeRham.cechDiff sX (fun r => WL r ⊓ U0L) 2 0 b₀ α =
      (-(φ (dvrRVal M z0B0L) * Ginv1 * φ (dvrBVec M A' 0 z0B0L i₁))) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) -
      (-(φ (dvrRVal M z0B0L) * Ginv0 * φ (dvrBVec M A' 0 z0B0L i₀))) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) := by
  intro _ b₀ r₀ r₁ i₀ i₁ V hV_U0 hV_G0 hV_G1 φ Ginv0 Ginv1
  rw [dvr_cechDiff_apply, cechDiff_fin2_sub_chart0]
  exact congrArg₂ (· - ·)
    (dvr_comp_b0_face ιL hιL (HodgeComputer.CechDeRham.opensInter_le_face _ α 0)
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (0 : Fin 2).succAbove) 0).trans inf_le_right)
      hV_U0 e0L i₁
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (0 : Fin 2).succAbove) 0).trans (hVr_G0 r₁))
      hV_G1 (dvrRVal M z0B0L) (dvrBVec M A' 0 z0B0L i₁) (dvrMu0 z0B0L c23_0 c31_0 c12_0))
    (dvr_comp_b0_face ιL hιL (HodgeComputer.CechDeRham.opensInter_le_face _ α 1)
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (1 : Fin 2).succAbove) 0).trans inf_le_right)
      hV_U0 e0L i₀
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (1 : Fin 2).succAbove) 0).trans (hVr_G0 r₀))
      hV_G0 (dvrRVal M z0B0L) (dvrBVec M A' 0 z0B0L i₀) (dvrMu0 z0B0L c23_0 c31_0 c12_0))

private lemma dvr_comp_hb0
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U0L : X.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hVr_G0 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 0))
    {B0L : Type} [CommRing B0L] [Algebra K B0L] [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (z0B0L : Fin 5 → B0L) (hz0_0 : z0B0L 0 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hR0_eq : dvrRVal M z0B0L = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4' * z0B0L 4)
    (hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0)
    (hnc0_dt : dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDtQ M z0B0L +
      (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDth M z0B0L +
      (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDtq M z0B0L = 0)
    (hnc0_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z0B0L k.castSucc +
      (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z0B0L k.castSucc +
      (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z0B0L k.castSucc)
    (hnc0_3z4 : 3 * z0B0L 4 ^ 2 = 3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2)
    (hpull0_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
        e0L.symm (evalCyclic H' z0B0L hnc0_cube f))
    (c23_0 c31_0 c12_0 : B0L)
    (hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (cL : HodgeComputer.CechDeRham.cechObj sX WL 2 1)
    (hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιL (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))) :
    let b₀ : HodgeComputer.CechDeRham.cechObj sX (fun r => WL r ⊓ U0L) 2 0 := fun α =>
      let r := α 0
      let i := idxI (fin32Equiv r).2
      let hle : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α ≤ U0L :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
      let hleG : letI := CyclicGradRing.gradedRing hH'_hom
          HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α ≤
            ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0) :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G0 r)
      let res0 := HodgeComputer.CechDeRham.secRes sX hle
      let Ginv := HodgeComputer.CechDeRham.secPullback hιL hleG (GInvSec hH'_hom i 0 le_rfl)
      (-(res0 (e0L.symm (dvrRVal M z0B0L)) * Ginv * res0 (e0L.symm (dvrBVec M A' 0 z0B0L i)))) •
        HodgeComputer.CechDeRham.deRhamMap (res0.comp e0L.symm.toAlgHom) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)
    HodgeComputer.CechDeRham.cechDiff sX (fun r => WL r ⊓ U0L) 2 0 b₀ =
      FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL := by
  intro b₀
  let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
  funext α
  set r₀ := α 0; set r₁ := α 1
  set i₀ := idxI (fin32Equiv r₀).2; set i₁ := idxI (fin32Equiv r₁).2
  set V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α
  have hV_U0 : V ≤ U0L := (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
  have hV_G0 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 0) :=
    (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G0 r₀)
  have hV_G1 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 0) :=
    (HodgeComputer.CechDeRham.opensInter_le _ α 1).trans (hVr_G0 r₁)
  let φ : B0L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_U0).comp e0L.symm.toAlgHom
  let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ 0 le_rfl)
  let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ 0 le_rfl)
  have hLHS := dvr_comp_hb0_lhs M (hH'_hom := hH'_hom) A' ιL hιL WL U0L hVr_G0 e0L z0B0L c23_0 c31_0 c12_0 α
  have hRHS := dvr_comp_hb0_rhs M (hH'_hom := hH'_hom) (hP4'_hom := hP4'_hom) hH'_sm
    ιL hιL WL U0L hWL_cov hU0L_Z0 hVr_G0 e0L z0B0L hR0_eq hnc0_cube hpull0_secOf cL hcL α
  rw [hLHS, hRHS]
  exact dvr_comp_hb0_ring M A' hA'_eq z0B0L hz0_0 hQ2_B0L hh_B0L hz4_B0L hnc0_dt
    c23_0 c31_0 c12_0 hunit_0 φ i₀ i₁
    (φ (evalCyclic H' z0B0L hnc0_cube (G_hom H' i₀)))
    (φ (evalCyclic H' z0B0L hnc0_cube (G_hom H' i₁)))
    Ginv0 Ginv1
    (dvr_comp_hG_eq_chart0 M z0B0L hnc0_cube hnc0_dH hnc0_3z4 φ i₀)
    (dvr_comp_hG_eq_chart0 M z0B0L hnc0_cube hnc0_dH hnc0_3z4 φ i₁)
    (dvr_comp_hinv_G_chart0 ιL hιL hV_U0 hU0L_Z0 e0L z0B0L hnc0_cube hpull0_secOf i₀ hV_G0)
    (dvr_comp_hinv_G_chart0 ιL hιL hV_U0 hU0L_Z0 e0L z0B0L hnc0_cube hpull0_secOf i₁ hV_G1)

private theorem regChart0Bundle_proof : RegChart0Bundle where
  dvr_comp_integrality := @dvr_comp_integrality
  dvr_comp_rel_eul_chart0 := @dvr_comp_rel_eul_chart0
  dvr_comp_rel_eul_chart1 := @dvr_comp_rel_eul_chart1
  dvr_comp_hb0 := @dvr_comp_hb0

end RegChart0Proof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegChart0Bundle :=
  FptGlobalOneForm.regChart0Bundle_proof
