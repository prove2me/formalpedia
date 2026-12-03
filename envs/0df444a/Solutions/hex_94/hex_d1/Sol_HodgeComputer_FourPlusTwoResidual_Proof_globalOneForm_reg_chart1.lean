-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:52:20.967158+00:00
-- url     : https://prove2.me/submissions/6f4c3749-54c8-43ea-8c76-cb76b4db3ff8

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_04.hex_05.Def_HodgeComputerFPT_GlobalOneForm_RegBundleChart1
import Theorems.hex_4a.hex_7d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_chart0

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegChart1Proof

private abbrev dvr_comp_rel_eul_chart0 := @RegChart0Bundle.dvr_comp_rel_eul_chart0 HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart0

private abbrev dvr_comp_rel_eul_chart1 := @RegChart0Bundle.dvr_comp_rel_eul_chart1 HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart0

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

private lemma dvr_comp_hbinf_rhs
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U1L : X.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (hVr_G1 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 1))
    {B1L : Type} [CommRing B1L] [Algebra K B1L] [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (z1B1L : Fin 5 → B1L)
    (hR1_eq : dvrRVal M z1B1L = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P4' * z1B1L 4)
    (hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0)
    (hpull1_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
        e1L.symm (evalCyclic H' z1B1L hnc1_cube f))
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
    let V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α
    let hV_U1 : V ≤ U1L := (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
    let hV_G0 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 1) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G1 r₀)
    let hV_G1 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 1) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 1).trans (hVr_G1 r₁)
    let φ : B1L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_U1).comp e1L.symm.toAlgHom
    let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ 1 le_rfl)
    let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ 1 le_rfl)
    FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL α =
      (-(φ (dvrRVal M z1B1L) * Ginv0 * Ginv1)) •
        ThetaForm (fun s => φ (z1B1L s)) (fun s => KaehlerDifferential.D K _ (φ (z1B1L s))) i₀ i₁ := by
  intro inst r₀ r₁ i₀ i₁ V hV_U1 hV_G0 hV_G1 φ Ginv0 Ginv1
  let cov := cov16 hH'_hom isUnit_six_K hH'_sm
  set a₀ := (fin32Equiv r₀).2; set a₁ := (fin32Equiv r₁).2; set k₀ := idxK a₀
  let U_int : (THScheme hH'_hom).Opens :=
    cov.open_ a₀ ⊓ cov.open_ a₁ ⊓ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1)
  have hU_0 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' k₀.castSucc) :=
    inf_le_left.trans inf_le_left
  have hU_1 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' (idxK a₁).castSucc) :=
    inf_le_left.trans inf_le_right
  have hU_Z1 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1) := inf_le_right
  have hU_1k0 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' k₀.castSucc) :=
    le_basicOpen_gk_of_le hH'_hom i₁ k₀ (idxK a₁) hU_1 (hU_0.trans (basicOpen_gk_le_Z hH'_hom i₀ k₀))
  have hU_01 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 1) :=
    le_basicOpen_gk_of_le hH'_hom i₀ 1 k₀ hU_0 hU_Z1
  have hU_11 : U_int ≤ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 1) :=
    le_basicOpen_gk_of_le hH'_hom i₁ 1 (idxK a₁) hU_1 hU_Z1
  have hV_Uint : V ≤ ιL ⁻¹ᵁ U_int := fun x hx =>
    ⟨⟨hWL_cov r₀ ((HodgeComputer.CechDeRham.opensInter_le _ α 0 hx).1),
      hWL_cov r₁ ((HodgeComputer.CechDeRham.opensInter_le _ α 1 hx).1)⟩,
      hU1L_Z1 (hV_U1 hx)⟩
  have hUint_cov : U_int ≤ (cov16 hH'_hom isUnit_six_K hH'_sm).inter (fun m => (fin32Equiv (α m)).2) := fun x hx =>
    (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m => by fin_cases m; exact hx.1.1; exact hx.1.2
  exact (dvr_comp_rhs_omega_pull 1 hH'_sm ιL hιL WL U1L hWL_cov cL hcL α U_int hU_01 hU_11 hU_0 hU_1k0 hUint_cov hV_Uint).trans
    (dvr_comp_rhs_omega_eval 1 M ιL hιL U1L V hV_U1 hU1L_Z1 e1L z1B1L hR1_eq hnc1_cube hpull1_secOf i₀ i₁ U_int hU_01 hU_11 hV_Uint hV_G0 hV_G1)

private lemma dvr_comp_hbinf_ring
    {B1L S : Type} [CommRing B1L] [CommRing S] [Algebra K B1L] [Algebra K S]
    [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z1B1L : Fin 5 → B1L) (hz1_1 : z1B1L 1 = 1)
    (hQ2_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B1L : z1B1L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hnc1_dt : dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDtQ M z1B1L +
      (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDth M z1B1L +
      (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDtq M z1B1L = 0)
    (c23_1 c30_1 c02_1 : B1L)
    (hunit_1 : c23_1 * (dvrDQ M z1B1L 2 * dvrDh M z1B1L 3 - dvrDQ M z1B1L 3 * dvrDh M z1B1L 2) +
      c30_1 * (dvrDQ M z1B1L 3 * dvrDh M z1B1L 0 - dvrDQ M z1B1L 0 * dvrDh M z1B1L 3) +
      c02_1 * (dvrDQ M z1B1L 0 * dvrDh M z1B1L 2 - dvrDQ M z1B1L 2 * dvrDh M z1B1L 0) = 1)
    (φ : B1L →ₐ[K] S) (i₀ i₁ : Fin 5) (G₀ G₁ Ginv0 Ginv1 : S)
    (hG0 : G₀ = φ (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1)) * φ (dvrDQ M z1B1L i₀) +
      φ (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) - dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) *
        φ (dvrDh M z1B1L i₀) +
      φ (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * φ (dvrDq M z1B1L i₀))
    (hG1 : G₁ = φ (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1)) * φ (dvrDQ M z1B1L i₁) +
      φ (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) - dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) *
        φ (dvrDh M z1B1L i₁) +
      φ (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * φ (dvrDq M z1B1L i₁))
    (hinv_G0 : Ginv0 * G₀ = 1) (hinv_G1 : Ginv1 * G₁ = 1) :
    (φ (dvrRVal M z1B1L) * Ginv1 * φ (dvrBVec M A' 1 z1B1L i₁)) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) -
    (φ (dvrRVal M z1B1L) * Ginv0 * φ (dvrBVec M A' 1 z1B1L i₀)) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
      (-(φ (dvrRVal M z1B1L) * Ginv0 * Ginv1)) •
        ThetaForm (fun s => φ (z1B1L s)) (fun s => KaehlerDifferential.D K _ (φ (z1B1L s))) i₀ i₁ := by
  let MR1 := M.map (algebraMap K R1)
  obtain ⟨hQ_rel_1, hh_rel_1, hq_rel_1, hQ_eul_1, hh_eul_1, hq_eul_1, ha_B1L⟩ :=
    dvr_comp_rel_eul_chart1 M A' hA'_eq z1B1L hz1_1 hQ2_B1L hh_B1L hz4_B1L
  apply Subtype.ext
  rw [Submodule.coe_sub, SetLike.val_smul, SetLike.val_smul, SetLike.val_smul]
  have hμ_val : (HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1)).1 =
      -(φ c23_1 • (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (algebraMap LGamma B1L tParamL))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (z1B1L 0))))) -
      φ c30_1 • (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (algebraMap LGamma B1L tParamL))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (z1B1L 2)))) -
      φ c02_1 • (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (algebraMap LGamma B1L tParamL))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (φ (z1B1L 3)))) := by
    rw [HodgeComputer.CechDeRham.deRhamMap_coe]
    simp only [dvrMu1, map_sub, map_neg, deRhamAlgMap_smul_app, map_mul, HodgeComputer.CechDeRham.deRhamAlgMap_ι,
      HodgeComputer.CechDeRham.kaehlerMap_D]
  rw [hμ_val]
  have hc := thetaForm_coboundary_chart1
    (KaehlerDifferential.D K _ (φ (algebraMap LGamma B1L tParamL)))
    (fun s => φ (z1B1L s)) (fun s => KaehlerDifferential.D K _ (φ (z1B1L s)))
    (by rw [hz1_1, map_one])
    (by rw [hz1_1, map_one, Derivation.map_one_eq_zero])
    (φ (dvrDtQ M z1B1L)) (φ (dvrDth M z1B1L)) (φ (dvrDtq M z1B1L))
    (fun s => φ (dvrDQ M z1B1L s)) (fun s => φ (dvrDh M z1B1L s)) (fun s => φ (dvrDq M z1B1L s))
    (map_zero _) (map_zero _) (map_one _)
    (by simpa [map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using congrArg (HodgeComputer.CechDeRham.kaehlerMap φ) hQ_rel_1)
    (by simpa [map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using congrArg (HodgeComputer.CechDeRham.kaehlerMap φ) hh_rel_1)
    (by simpa [map_neg, map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using congrArg (HodgeComputer.CechDeRham.kaehlerMap φ) hq_rel_1)
    (by simpa [map_neg, map_add, map_mul] using congrArg φ hQ_eul_1)
    (by simpa [map_neg, map_add, map_mul] using congrArg φ hh_eul_1)
    (by simpa [map_neg, map_add, map_mul, map_ofNat] using congrArg φ hq_eul_1)
    (φ c23_1) (φ c30_1) (φ c02_1)
    (by simpa [map_add, map_mul, map_sub, map_one] using congrArg φ hunit_1)
    (φ (dvrEvR1 z1B1L (linChangeHom MR1 g2_R1)))
    (φ (dvrEvR1 z1B1L (linChangeHom MR1 A_R1) - dvrEvR1 z1B1L (linChangeHom MR1 B_R1)))
    (φ (3 * dvrEvR1 z1B1L (linChangeHom MR1 Q1_R1) ^ 2))
    (φ (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (A' 1 2)))
    (φ (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (A' 1 3)))
    (φ (dvrRVal M z1B1L))
    (by simpa [map_add, map_mul, map_one] using congrArg φ ha_B1L)
    (by simpa [map_add, map_mul, map_zero] using congrArg φ hnc1_dt)
    i₀ i₁ G₀ G₁ Ginv0 Ginv1 hG0 hG1 hinv_G0 hinv_G1
  have hB_eq : ∀ s : Fin 5, φ (dvrBVec M A' 1 z1B1L s) =
      φ (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (A' 1 2)) *
        (φ (dvrDtQ M z1B1L) * φ (dvrDh M z1B1L s) - φ (dvrDth M z1B1L) * φ (dvrDQ M z1B1L s)) +
      φ (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (A' 1 3)) *
        (φ (dvrDth M z1B1L) * φ (dvrDq M z1B1L s) - φ (dvrDtq M z1B1L) * φ (dvrDh M z1B1L s)) := fun s => by
    simp only [dvrBVec, map_add, map_mul, map_sub]
  rw [hB_eq i₀, hB_eq i₁]
  exact hc.symm

private lemma cechDiff_fin2_sub {M : Type*} [AddCommGroup M] (f : Fin 2 → M) :
    (∑ m : Fin 2, (-1 : ℤ) ^ m.1 • f m) = f 0 - f 1 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]

private lemma dvr_comp_b1_face
    {H' : MvPolynomial (Fin 4) K} {hH'_hom : H'.IsHomogeneous 6}
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    {V W U1L : X.Opens} (hVW : V ≤ W) (hWU1 : W ≤ U1L) (hVU1 : V ≤ U1L)
    {B1L : Type} [CommRing B1L] [Algebra K B1L]
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (i : Fin 5)
    (hW_G : letI := CyclicGradRing.gradedRing hH'_hom
      W ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1))
    (hV_G : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1))
    (rVal bVal : B1L) (μ : HodgeComputer.CechDeRham.deRhamModule K B1L 2) :
    let resW := HodgeComputer.CechDeRham.secRes sX hWU1
    let resV := HodgeComputer.CechDeRham.secRes sX hVU1
    let φ : B1L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := resV.comp e1L.symm.toAlgHom
    HodgeComputer.CechDeRham.deRhamSecRes sX hVW 2
      ((resW (e1L.symm rVal) *
        HodgeComputer.CechDeRham.secPullback hιL hW_G (GInvSec hH'_hom i 1 le_rfl) *
        resW (e1L.symm bVal)) •
        HodgeComputer.CechDeRham.deRhamMap (resW.comp e1L.symm.toAlgHom) 2 μ) =
    (φ rVal * HodgeComputer.CechDeRham.secPullback hιL hV_G (GInvSec hH'_hom i 1 le_rfl) * φ bVal) •
      HodgeComputer.CechDeRham.deRhamMap φ 2 μ := by
  intro resW resV φ
  change HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hVW) 2 _ = _
  rw [HodgeComputer.CechDeRham.deRhamMap_smul, deRhamMap_comp_app]
  exact deRham_smul_congr
    (by simp only [resW, map_mul, dvr_secRes_secPullback, dvr_secRes_comp_apply]; rfl)
    (AlgHom.ext fun x => dvr_secRes_comp_apply sX hVW hWU1 (e1L.symm x))

private lemma dvr_comp_hG_eq_chart1
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' : MvPolynomial (Fin 4) K}
    {B1L S : Type} [CommRing B1L] [CommRing S] [Algebra K B1L] [Algebra K S]
    [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    (z1B1L : Fin 5 → B1L)
    (hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0)
    (hnc1_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z1B1L k.castSucc +
      (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z1B1L k.castSucc +
      (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z1B1L k.castSucc)
    (hnc1_3z4 : 3 * z1B1L 4 ^ 2 = 3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2)
    (φ : B1L →ₐ[K] S) (s : Fin 5) :
    φ (evalCyclic H' z1B1L hnc1_cube (G_hom H' s)) =
      φ (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1)) * φ (dvrDQ M z1B1L s) +
      φ (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * φ (dvrDh M z1B1L s) +
      φ (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * φ (dvrDq M z1B1L s) := by
  refine Fin.lastCases ?_ (fun k => ?_) s
  · rw [show Fin.last 4 = (4 : Fin 5) from rfl, evalCyclic_G_hom_last, hnc1_3z4,
      show (4 : Fin 5) = Fin.last 4 from rfl, dvrDQ_last, dvrDh_last, dvrDq_last]
    simp
  · rw [evalCyclic_G_hom_castSucc, hnc1_dH k]
    simp only [map_add, map_mul]

private lemma dvr_comp_hinv_G_chart1
    {H' : MvPolynomial (Fin 4) K} {hH'_hom : H'.IsHomogeneous 6}
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    {U1L V : X.Opens} (hV_U1 : V ≤ U1L)
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    {B1L : Type} [CommRing B1L] [Algebra K B1L]
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (z1B1L : Fin 5 → B1L)
    (hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0)
    (hpull1_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
        e1L.symm (evalCyclic H' z1B1L hnc1_cube f))
    (i : Fin 5)
    (hV_G : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1)) :
    let φ : B1L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V :=
      (HodgeComputer.CechDeRham.secRes sX hV_U1).comp e1L.symm.toAlgHom
    HodgeComputer.CechDeRham.secPullback hιL hV_G (GInvSec hH'_hom i 1 le_rfl) *
      φ (evalCyclic H' z1B1L hnc1_cube (G_hom H' i)) = 1 := by
  intro φ
  have hG := congrArg (HodgeComputer.CechDeRham.secPullback hιL hV_G) (GInvSec_mul_GSec hH'_hom i 1 le_rfl)
  rw [map_mul, map_one] at hG
  have hGsec : HodgeComputer.CechDeRham.secPullback hιL hV_G (GSec hH'_hom 1 (basicOpen_gk_le_Z hH'_hom i 1) i) =
      φ (evalCyclic H' z1B1L hnc1_cube (G_hom H' i)) := by
    have hres : GSec hH'_hom 1 (basicOpen_gk_le_Z hH'_hom i 1) i =
        HodgeComputer.CechDeRham.secRes (sTH hH'_hom) (basicOpen_gk_le_Z hH'_hom i 1)
          (secOf hH'_hom 1 le_rfl (G_hom H' i) (G_hom_mem hH'_hom i)) :=
      (secOf_res hH'_hom 1 _ le_rfl _ _).symm
    rw [hres, dvr_secPullback_secRes, ← dvr_secRes_secPullback hιL hV_U1 hU1L_Z1,
      hpull1_secOf (G_hom H' i) (G_hom_mem hH'_hom i)]; rfl
  rwa [hGsec] at hG

private lemma dvr_comp_hbinf_lhs
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' : MvPolynomial (Fin 4) K} {hH'_hom : H'.IsHomogeneous 6}
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U1L : X.Opens)
    (hVr_G1 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 1))
    {B1L : Type} [CommRing B1L] [Algebra K B1L] [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (z1B1L : Fin 5 → B1L) (c23_1 c30_1 c02_1 : B1L)
    (α : Fin 2 → Fin 32) :
    let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
    let binf : HodgeComputer.CechDeRham.cechObj sX (fun r => WL r ⊓ U1L) 2 0 := fun β =>
      let r := β 0
      let i := idxI (fin32Equiv r).2
      let hle : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) β ≤ U1L :=
        (HodgeComputer.CechDeRham.opensInter_le _ β 0).trans inf_le_right
      let hleG : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) β ≤
            ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1) :=
        (HodgeComputer.CechDeRham.opensInter_le _ β 0).trans (hVr_G1 r)
      let res1 := HodgeComputer.CechDeRham.secRes sX hle
      let Ginv := HodgeComputer.CechDeRham.secPullback hιL hleG (GInvSec hH'_hom i 1 le_rfl)
      (res1 (e1L.symm (dvrRVal M z1B1L)) * Ginv * res1 (e1L.symm (dvrBVec M A' 1 z1B1L i))) •
        HodgeComputer.CechDeRham.deRhamMap (res1.comp e1L.symm.toAlgHom) 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1)
    let r₀ := α 0; let r₁ := α 1
    let i₀ := idxI (fin32Equiv r₀).2; let i₁ := idxI (fin32Equiv r₁).2
    let V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α
    let hV_U1 : V ≤ U1L := (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
    let hV_G0 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 1) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G1 r₀)
    let hV_G1 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 1) :=
      (HodgeComputer.CechDeRham.opensInter_le _ α 1).trans (hVr_G1 r₁)
    let φ : B1L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_U1).comp e1L.symm.toAlgHom
    let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ 1 le_rfl)
    let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ 1 le_rfl)
    HodgeComputer.CechDeRham.cechDiff sX (fun r => WL r ⊓ U1L) 2 0 binf α =
      (φ (dvrRVal M z1B1L) * Ginv1 * φ (dvrBVec M A' 1 z1B1L i₁)) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) -
      (φ (dvrRVal M z1B1L) * Ginv0 * φ (dvrBVec M A' 1 z1B1L i₀)) • HodgeComputer.CechDeRham.deRhamMap φ 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) := by
  intro _ binf r₀ r₁ i₀ i₁ V hV_U1 hV_G0 hV_G1 φ Ginv0 Ginv1
  rw [dvr_cechDiff_apply, cechDiff_fin2_sub]
  exact congrArg₂ (· - ·)
    (dvr_comp_b1_face ιL hιL (HodgeComputer.CechDeRham.opensInter_le_face _ α 0)
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (0 : Fin 2).succAbove) 0).trans inf_le_right)
      hV_U1 e1L i₁
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (0 : Fin 2).succAbove) 0).trans (hVr_G1 r₁))
      hV_G1 (dvrRVal M z1B1L) (dvrBVec M A' 1 z1B1L i₁) (dvrMu1 z1B1L c23_1 c30_1 c02_1))
    (dvr_comp_b1_face ιL hιL (HodgeComputer.CechDeRham.opensInter_le_face _ α 1)
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (1 : Fin 2).succAbove) 0).trans inf_le_right)
      hV_U1 e1L i₀
      ((HodgeComputer.CechDeRham.opensInter_le _ (α ∘ (1 : Fin 2).succAbove) 0).trans (hVr_G1 r₀))
      hV_G0 (dvrRVal M z1B1L) (dvrBVec M A' 1 z1B1L i₀) (dvrMu1 z1B1L c23_1 c30_1 c02_1))

private lemma dvr_comp_hbinf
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
    (WL : Fin 32 → X.Opens) (U1L : X.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (hVr_G1 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 1))
    {B1L : Type} [CommRing B1L] [Algebra K B1L] [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (z1B1L : Fin 5 → B1L) (hz1_1 : z1B1L 1 = 1)
    (hQ2_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B1L : z1B1L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hR1_eq : dvrRVal M z1B1L = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P4' * z1B1L 4)
    (hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0)
    (hnc1_dt : dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDtQ M z1B1L +
      (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDth M z1B1L +
      (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDtq M z1B1L = 0)
    (hnc1_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z1B1L k.castSucc +
      (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z1B1L k.castSucc +
      (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z1B1L k.castSucc)
    (hnc1_3z4 : 3 * z1B1L 4 ^ 2 = 3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2)
    (hpull1_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
        e1L.symm (evalCyclic H' z1B1L hnc1_cube f))
    (c23_1 c30_1 c02_1 : B1L)
    (hunit_1 : c23_1 * (dvrDQ M z1B1L 2 * dvrDh M z1B1L 3 - dvrDQ M z1B1L 3 * dvrDh M z1B1L 2) +
      c30_1 * (dvrDQ M z1B1L 3 * dvrDh M z1B1L 0 - dvrDQ M z1B1L 0 * dvrDh M z1B1L 3) +
      c02_1 * (dvrDQ M z1B1L 0 * dvrDh M z1B1L 2 - dvrDQ M z1B1L 2 * dvrDh M z1B1L 0) = 1)
    (cL : HodgeComputer.CechDeRham.cechObj sX WL 2 1)
    (hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιL (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))) :
    let binf : HodgeComputer.CechDeRham.cechObj sX (fun r => WL r ⊓ U1L) 2 0 := fun α =>
      let r := α 0
      let i := idxI (fin32Equiv r).2
      let hle : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α ≤ U1L :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
      let hleG : letI := CyclicGradRing.gradedRing hH'_hom
          HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α ≤
            ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1) :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G1 r)
      let res1 := HodgeComputer.CechDeRham.secRes sX hle
      let Ginv := HodgeComputer.CechDeRham.secPullback hιL hleG (GInvSec hH'_hom i 1 le_rfl)
      (res1 (e1L.symm (dvrRVal M z1B1L)) * Ginv * res1 (e1L.symm (dvrBVec M A' 1 z1B1L i))) •
        HodgeComputer.CechDeRham.deRhamMap (res1.comp e1L.symm.toAlgHom) 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1)
    HodgeComputer.CechDeRham.cechDiff sX (fun r => WL r ⊓ U1L) 2 0 binf =
      FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL := by
  intro binf
  let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
  funext α
  set r₀ := α 0; set r₁ := α 1
  set i₀ := idxI (fin32Equiv r₀).2; set i₁ := idxI (fin32Equiv r₁).2
  set V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α
  have hV_U1 : V ≤ U1L := (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
  have hV_G0 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₀ * Z_hom H' 1) :=
    (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G1 r₀)
  have hV_G1 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i₁ * Z_hom H' 1) :=
    (HodgeComputer.CechDeRham.opensInter_le _ α 1).trans (hVr_G1 r₁)
  let φ : B1L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_U1).comp e1L.symm.toAlgHom
  let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i₀ 1 le_rfl)
  let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i₁ 1 le_rfl)
  have hLHS := dvr_comp_hbinf_lhs M (hH'_hom := hH'_hom) A' ιL hιL WL U1L hVr_G1 e1L z1B1L c23_1 c30_1 c02_1 α
  have hRHS := dvr_comp_hbinf_rhs M (hH'_hom := hH'_hom) (hP4'_hom := hP4'_hom) hH'_sm
    ιL hιL WL U1L hWL_cov hU1L_Z1 hVr_G1 e1L z1B1L hR1_eq hnc1_cube hpull1_secOf cL hcL α
  rw [hLHS, hRHS]
  exact dvr_comp_hbinf_ring M A' hA'_eq z1B1L hz1_1 hQ2_B1L hh_B1L hz4_B1L hnc1_dt
    c23_1 c30_1 c02_1 hunit_1 φ i₀ i₁
    (φ (evalCyclic H' z1B1L hnc1_cube (G_hom H' i₀)))
    (φ (evalCyclic H' z1B1L hnc1_cube (G_hom H' i₁)))
    Ginv0 Ginv1
    (dvr_comp_hG_eq_chart1 M z1B1L hnc1_cube hnc1_dH hnc1_3z4 φ i₀)
    (dvr_comp_hG_eq_chart1 M z1B1L hnc1_cube hnc1_dH hnc1_3z4 φ i₁)
    (dvr_comp_hinv_G_chart1 ιL hιL hV_U1 hU1L_Z1 e1L z1B1L hnc1_cube hpull1_secOf i₀ hV_G0)
    (dvr_comp_hinv_G_chart1 ιL hιL hV_U1 hU1L_Z1 e1L z1B1L hnc1_cube hpull1_secOf i₁ hV_G1)

private lemma dvr_comp_hmu1_eq_01
    {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (hz0_0 : z0B0L 0 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (c23_0 c31_0 c12_0 : B0L) (c23_1 c30_1 c02_1 : B1L)
    (hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (hunit_1 : c23_1 * (dvrDQ M z1B1L 2 * dvrDh M z1B1L 3 - dvrDQ M z1B1L 3 * dvrDh M z1B1L 2) +
      c30_1 * (dvrDQ M z1B1L 3 * dvrDh M z1B1L 0 - dvrDQ M z1B1L 0 * dvrDh M z1B1L 3) +
      c02_1 * (dvrDQ M z1B1L 0 * dvrDh M z1B1L 2 - dvrDQ M z1B1L 2 * dvrDh M z1B1L 0) = 1)
    (hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1)
    (hdt_eq : inc1_01 (algebraMap LGamma B1L tParamL) = inc0_01 (algebraMap LGamma B0L tParamL))
    (hz2_sc : inc1_01 (z1B1L 2) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 2))
    (hz3_sc : inc1_01 (z1B1L 3) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 3))
    (hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P)) :
    HodgeComputer.CechDeRham.deRhamMap inc1_01 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
      -(inc0_01 (z0B0L 1) • HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)) := by
  let ML := M.map (algebraMap K LGamma)
  let MR1 := M.map (algebraMap K R1)
  let S_B01L : B01L := inc1_01 (z1B1L 0)
  have hpd_Q2 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q2_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML Q2_L) := fun k => by rw [← dvr_Q2_R1_map M, MvPolynomial.pderiv_map]
  have hpd_h : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 h_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML h_L) := fun k => by rw [← dvr_h_R1_map M, MvPolynomial.pderiv_map]
  obtain ⟨hQ_rel_0, hh_rel_0, _, hQ_eul_0, hh_eul_0, _, _, _⟩ :=
    dvr_comp_rel_eul_chart0 M A' hA'_eq z0B0L hz0_0 hQ2_B0L hh_B0L hz4_B0L
  apply Subtype.ext
  rw [Submodule.coe_neg, SetLike.val_smul, HodgeComputer.CechDeRham.deRhamMap_coe, HodgeComputer.CechDeRham.deRhamMap_coe]
  simp only [dvrMu1, dvrMu0, map_sub, map_neg, deRhamAlgMap_smul_app, map_mul,
    HodgeComputer.CechDeRham.deRhamAlgMap_ι, HodgeComputer.CechDeRham.kaehlerMap_D]
  rw [hdt_eq]
  have hD_S : KaehlerDifferential.D K B01L (inc1_01 (z1B1L 0)) =
      (-(S_B01L ^ 2)) • KaehlerDifferential.D K B01L (inc0_01 (z0B0L 1)) := by
    have h1 := congrArg (KaehlerDifferential.D K B01L) hTS_01
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
    have h2 := congrArg (S_B01L • ·) h1
    rw [smul_add, smul_smul, smul_smul, mul_comm S_B01L (inc0_01 (z0B0L 1)), hTS_01, one_smul, smul_zero] at h2
    have h3 := eq_neg_of_add_eq_zero_left h2
    simpa only [S_B01L, pow_two, neg_smul] using h3
  have hD_z2 : KaehlerDifferential.D K B01L (inc1_01 (z1B1L 2)) =
      S_B01L • KaehlerDifferential.D K B01L (inc0_01 (z0B0L 2)) -
      (S_B01L ^ 2 * inc0_01 (z0B0L 2)) • KaehlerDifferential.D K B01L (inc0_01 (z0B0L 1)) := by
    rw [hz2_sc, Derivation.leibniz, hD_S, smul_smul]
    dsimp only [S_B01L]
    rw [mul_neg, neg_smul, mul_comm (inc0_01 (z0B0L 2)) _]
    abel
  have hD_z3 : KaehlerDifferential.D K B01L (inc1_01 (z1B1L 3)) =
      S_B01L • KaehlerDifferential.D K B01L (inc0_01 (z0B0L 3)) -
      (S_B01L ^ 2 * inc0_01 (z0B0L 3)) • KaehlerDifferential.D K B01L (inc0_01 (z0B0L 1)) := by
    rw [hz3_sc, Derivation.leibniz, hD_S, smul_smul]
    dsimp only [S_B01L]
    rw [mul_neg, neg_smul, mul_comm (inc0_01 (z0B0L 3)) _]
    abel
  have hQ2_hom : (linChangeHom ML Q2_L).IsHomogeneous 2 := isHomogeneous_linChangeHom ML (polyQ2_isHomogeneous _)
  have hh_hom : (linChangeHom ML h_L).IsHomogeneous 3 := isHomogeneous_linChangeHom ML (polyCurveH_isHomogeneous _)
  have hdQ_sc : ∀ k : Fin 4, inc1_01 (dvrDQ M z1B1L k.castSucc) = S_B01L * inc0_01 (dvrDQ M z0B0L k.castSucc) := fun k => by
    rw [dvrDQ_castSucc, dvrDQ_castSucc]
    dsimp only [dvrEvR1]; rw [hpd_Q2]
    simpa [pow_one] using hscale_01 (pderiv_isHomogeneous hQ2_hom k)
  have hdh_sc : ∀ k : Fin 4, inc1_01 (dvrDh M z1B1L k.castSucc) = S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L k.castSucc) := fun k => by
    rw [dvrDh_castSucc, dvrDh_castSucc]
    dsimp only [dvrEvR1]; rw [hpd_h]
    exact hscale_01 (pderiv_isHomogeneous hh_hom k)
  have hunit1_01 := congrArg inc1_01 hunit_1
  simp only [map_add, map_mul, map_sub, map_one] at hunit1_01
  have hunit1_sc : inc1_01 c23_1 * ((S_B01L * inc0_01 (dvrDQ M z0B0L 2)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L 3)) -
        (S_B01L * inc0_01 (dvrDQ M z0B0L 3)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L 2))) +
      inc1_01 c30_1 * ((S_B01L * inc0_01 (dvrDQ M z0B0L 3)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L 0)) -
        (S_B01L * inc0_01 (dvrDQ M z0B0L 0)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L 3))) +
      inc1_01 c02_1 * ((S_B01L * inc0_01 (dvrDQ M z0B0L 0)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L 2)) -
        (S_B01L * inc0_01 (dvrDQ M z0B0L 2)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L 0))) = 1 := by
    change inc1_01 c23_1 * ((S_B01L * inc0_01 (dvrDQ M z0B0L (2 : Fin 4).castSucc)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L (3 : Fin 4).castSucc)) -
          (S_B01L * inc0_01 (dvrDQ M z0B0L (3 : Fin 4).castSucc)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L (2 : Fin 4).castSucc))) +
        inc1_01 c30_1 * ((S_B01L * inc0_01 (dvrDQ M z0B0L (3 : Fin 4).castSucc)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L (0 : Fin 4).castSucc)) -
          (S_B01L * inc0_01 (dvrDQ M z0B0L (0 : Fin 4).castSucc)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L (3 : Fin 4).castSucc))) +
        inc1_01 c02_1 * ((S_B01L * inc0_01 (dvrDQ M z0B0L (0 : Fin 4).castSucc)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L (2 : Fin 4).castSucc)) -
          (S_B01L * inc0_01 (dvrDQ M z0B0L (2 : Fin 4).castSucc)) * (S_B01L ^ 2 * inc0_01 (dvrDh M z0B0L (0 : Fin 4).castSucc))) = 1
    rw [← hdQ_sc 0, ← hdQ_sc 2, ← hdQ_sc 3, ← hdh_sc 0, ← hdh_sc 2, ← hdh_sc 3]
    exact hunit1_01
  exact mu1_eq_neg_T_smul_mu0
    (KaehlerDifferential.D K B01L (inc0_01 (algebraMap LGamma B0L tParamL)))
    (inc0_01 (z0B0L 1)) S_B01L (inc0_01 (z0B0L 2)) (inc0_01 (z0B0L 3)) hTS_01
    (KaehlerDifferential.D K B01L (inc0_01 (z0B0L 1)))
    (KaehlerDifferential.D K B01L (inc0_01 (z0B0L 2)))
    (KaehlerDifferential.D K B01L (inc0_01 (z0B0L 3)))
    (inc0_01 (dvrDtQ M z0B0L)) (inc0_01 (dvrDth M z0B0L))
    (fun k => inc0_01 (dvrDQ M z0B0L k.castSucc)) (fun k => inc0_01 (dvrDh M z0B0L k.castSucc))
    (by simpa [map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using
      congrArg (HodgeComputer.CechDeRham.kaehlerMap inc0_01) hQ_rel_0)
    (by simpa [map_add, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] using
      congrArg (HodgeComputer.CechDeRham.kaehlerMap inc0_01) hh_rel_0)
    (by simpa [map_neg, map_add, map_mul] using congrArg inc0_01 hQ_eul_0)
    (by simpa [map_neg, map_add, map_mul] using congrArg inc0_01 hh_eul_0)
    (inc0_01 c23_0) (inc0_01 c31_0) (inc0_01 c12_0)
    (inc1_01 c23_1) (inc1_01 c30_1) (inc1_01 c02_1)
    (by simpa [map_add, map_mul, map_sub, map_one] using congrArg inc0_01 hunit_0)
    hunit1_sc
    (KaehlerDifferential.D K B01L (inc1_01 (z1B1L 0)))
    (KaehlerDifferential.D K B01L (inc1_01 (z1B1L 2)))
    (KaehlerDifferential.D K B01L (inc1_01 (z1B1L 3)))
    hD_S hD_z2 hD_z3

private lemma dvr_comp_B1_scale
    {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (i : Fin 5) :
    let S_B01L : B01L := inc1_01 (z1B1L 0)
    let A12_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)
    let A13_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3)
    inc1_01 (dvrBVec M A' 1 z1B1L i) = S_B01L ^ (38 - wt5 i) *
      inc0_01 (A12_B0L * (dvrDtQ M z0B0L * dvrDh M z0B0L i - dvrDth M z0B0L * dvrDQ M z0B0L i) +
        A13_B0L * (dvrDth M z0B0L * dvrDq M z0B0L i - dvrDtq M z0B0L * dvrDh M z0B0L i)) := by
  intro S_B01L A12_B0L A13_B0L
  let ML := M.map (algebraMap K LGamma)
  let MR1 := M.map (algebraMap K R1)
  have hpd_Q2 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q2_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML Q2_L) := fun k => by rw [← dvr_Q2_R1_map M, MvPolynomial.pderiv_map]
  have hpd_h : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 h_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML h_L) := fun k => by rw [← dvr_h_R1_map M, MvPolynomial.pderiv_map]
  have hpd_Q1 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q1_R1)) =
      MvPolynomial.pderiv k (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) := fun k => by
    rw [← dvr_Q1_R1_map M, MvPolynomial.pderiv_map]
  have hA12_sc : inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (A' 1 2)) =
      S_B01L ^ 33 * inc0_01 A12_B0L := hscale_01 (hA'_hom 1 2)
  have hA13_sc : inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (A' 1 3)) =
      S_B01L ^ 33 * inc0_01 A13_B0L := hscale_01 (hA'_hom 1 3)
  have hdtQ_sc : inc1_01 (dvrDtQ M z1B1L) = S_B01L ^ 2 * inc0_01 (dvrDtQ M z0B0L) :=
    hscale_01 ((derMvPoly_isHomogeneous derR1 (isHomogeneous_linChangeHom MR1 (polyQ2_isHomogeneous _))).map r1ToLGamma)
  have hdth_sc : inc1_01 (dvrDth M z1B1L) = S_B01L ^ 3 * inc0_01 (dvrDth M z0B0L) :=
    hscale_01 ((derMvPoly_isHomogeneous derR1 (isHomogeneous_linChangeHom MR1 (polyCurveH_isHomogeneous _))).map r1ToLGamma)
  have hdtq_sc : inc1_01 (dvrDtq M z1B1L) = S_B01L ^ 2 * inc0_01 (dvrDtq M z0B0L) :=
    hscale_01 ((derMvPoly_isHomogeneous derR1 (isHomogeneous_linChangeHom MR1 (polyQ1_isHomogeneous _))).map r1ToLGamma)
  have hQ2_hom : (linChangeHom ML Q2_L).IsHomogeneous 2 := isHomogeneous_linChangeHom ML (polyQ2_isHomogeneous _)
  have hh_hom : (linChangeHom ML h_L).IsHomogeneous 3 := isHomogeneous_linChangeHom ML (polyCurveH_isHomogeneous _)
  have hQ1_hom : (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)).IsHomogeneous 2 :=
    isHomogeneous_linChangeHom ML ((polyQ1_isHomogeneous _).map r1ToLGamma)
  have hdQ_sc : inc1_01 (dvrDQ M z1B1L i) = S_B01L ^ (2 - wt5 i) * inc0_01 (dvrDQ M z0B0L i) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [dvrDQ_last, dvrDQ_last, map_zero, map_zero, mul_zero]
    · have hw : wt5 k.castSucc = 1 := by fin_cases k <;> decide
      rw [hw, dvrDQ_castSucc, dvrDQ_castSucc]
      dsimp only [dvrEvR1]; rw [hpd_Q2]
      exact hscale_01 (pderiv_isHomogeneous hQ2_hom k)
  have hdh_sc : inc1_01 (dvrDh M z1B1L i) = S_B01L ^ (3 - wt5 i) * inc0_01 (dvrDh M z0B0L i) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [dvrDh_last, dvrDh_last, map_zero, map_zero, mul_zero]
    · have hw : wt5 k.castSucc = 1 := by fin_cases k <;> decide
      rw [hw, dvrDh_castSucc, dvrDh_castSucc]
      dsimp only [dvrEvR1]; rw [hpd_h]
      exact hscale_01 (pderiv_isHomogeneous hh_hom k)
  have hdq_sc : inc1_01 (dvrDq M z1B1L i) = S_B01L ^ (2 - wt5 i) * inc0_01 (dvrDq M z0B0L i) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [dvrDq_last, dvrDq_last, map_one, map_one, show wt5 (Fin.last 4) = 2 from rfl,
        Nat.sub_self, pow_zero, one_mul]
    · have hw : wt5 k.castSucc = 1 := by fin_cases k <;> decide
      rw [hw, dvrDq_castSucc, dvrDq_castSucc]
      dsimp only [dvrEvR1]; rw [hpd_Q1]
      exact hscale_01 (pderiv_isHomogeneous hQ1_hom k)
  dsimp only [dvrBVec]
  simp only [map_add, map_mul, map_sub, hA12_sc, hA13_sc, hdtQ_sc, hdth_sc, hdtq_sc, hdQ_sc, hdh_sc, hdq_sc]
  have hwi := wt5_le_two i
  have he1 : S_B01L ^ 33 * (S_B01L ^ 2 * S_B01L ^ (3 - wt5 i)) = S_B01L ^ (38 - wt5 i) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have he2 : S_B01L ^ 33 * (S_B01L ^ 3 * S_B01L ^ (2 - wt5 i)) = S_B01L ^ (38 - wt5 i) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  linear_combination
    (inc0_01 A12_B0L * inc0_01 (dvrDtQ M z0B0L) * inc0_01 (dvrDh M z0B0L i) -
      inc0_01 A13_B0L * inc0_01 (dvrDtq M z0B0L) * inc0_01 (dvrDh M z0B0L i)) * he1
    + (inc0_01 A13_B0L * inc0_01 (dvrDth M z0B0L) * inc0_01 (dvrDq M z0B0L i) -
      inc0_01 A12_B0L * inc0_01 (dvrDth M z0B0L) * inc0_01 (dvrDQ M z0B0L i)) * he2

private theorem regChart1Bundle_proof : RegChart1Bundle where
  dvr_comp_hbinf := @dvr_comp_hbinf
  dvr_comp_hmu1_eq_01 := @dvr_comp_hmu1_eq_01
  dvr_comp_B1_scale := @dvr_comp_B1_scale

end RegChart1Proof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegChart1Bundle :=
  FptGlobalOneForm.regChart1Bundle_proof
