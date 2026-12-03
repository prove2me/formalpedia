-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_htheta
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:54:19.892164+00:00
-- url     : https://prove2.me/submissions/d024a011-34c2-4f7d-a008-a4e342afeffa

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_70.hex_b3.Def_HodgeComputerFPT_GlobalOneForm_RegBundleTrace
import Theorems.hex_4a.hex_7d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_chart0
import Theorems.hex_94.hex_d1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_chart1

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegHThetaProof

private abbrev dvr_comp_rel_eul_chart0 := @RegChart0Bundle.dvr_comp_rel_eul_chart0 HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart0

private abbrev dvr_comp_B1_scale := @RegChart1Bundle.dvr_comp_B1_scale HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart1

private lemma dvr_comp_htheta_main
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (U0L U1L V : X.Opens)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (i : Fin 5)
    (hV_01 : V ≤ U0L ⊓ U1L)
    (hV_G0 : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0))
    (hV_G1 : letI := CyclicGradRing.gradedRing hH'_hom
      V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1))
    {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (e01L : HodgeComputer.CechDeRham.Sec sX (U0L ⊓ U1L) ≃ₐ[K] B01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (he01_left : ∀ x : B0L, e01L (HodgeComputer.CechDeRham.secRes sX inf_le_left (e0L.symm x)) = inc0_01 x)
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (hz0_0 : z0B0L 0 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hR0_eq : dvrRVal M z0B0L = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4' * z0B0L 4)
    (hR1_eq : dvrRVal M z1B1L = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P4' * z1B1L 4)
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
    (c23_0 c31_0 c12_0 : B0L) (c23_1 c30_1 c02_1 : B1L)
    (hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1)
    (hz4_sc : inc1_01 (z1B1L 4) = inc1_01 (z1B1L 0) ^ 2 * inc0_01 (z0B0L 4))
    (hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (hscale_01_K : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (hμ1_eq_01 : HodgeComputer.CechDeRham.deRhamMap inc1_01 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
      -(inc0_01 (z0B0L 1) • HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))) :
    let ψ : B01L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_01).comp e01L.symm.toAlgHom
    let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i 0 le_rfl)
    let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i 1 le_rfl)
    let A02_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2)
    let A03_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3)
    let A12_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)
    let A13_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3)
    let S_B01L : B01L := inc1_01 (z1B1L 0)
    (-(ψ (inc0_01 (dvrRVal M z0B0L)) * Ginv0 *
      (ψ (inc0_01 A02_B0L) * (ψ (inc0_01 (dvrDtQ M z0B0L)) * ψ (inc0_01 (dvrDh M z0B0L i)) -
        ψ (inc0_01 (dvrDth M z0B0L)) * ψ (inc0_01 (dvrDQ M z0B0L i))) +
      ψ (inc0_01 A03_B0L) * (ψ (inc0_01 (dvrDth M z0B0L)) * ψ (inc0_01 (dvrDq M z0B0L i)) -
        ψ (inc0_01 (dvrDtq M z0B0L)) * ψ (inc0_01 (dvrDh M z0B0L i)))))) •
      HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc0_01) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) -
    (ψ (inc1_01 (dvrRVal M z1B1L)) * Ginv1 * ψ (inc1_01 (dvrBVec M A' 1 z1B1L i))) •
      HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc1_01) 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
    (ψ S_B01L ^ 37 * (ψ (inc0_01 A02_B0L) * ψ (inc0_01 A13_B0L) - ψ (inc0_01 A03_B0L) * ψ (inc0_01 A12_B0L)) *
      ψ (inc0_01 (dvrRVal M z0B0L)) * ψ (inc0_01 (dvrDth M z0B0L))) •
      HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc0_01) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) := by
  intro ψ Ginv0 Ginv1 A02_B0L A03_B0L A12_B0L A13_B0L S_B01L
  let MR1 := M.map (algebraMap K R1)
  let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
  obtain ⟨_, _, _, _, _, _, ha_B0L, hA1_B0L⟩ :=
    dvr_comp_rel_eul_chart0 M A' hA'_eq z0B0L hz0_0 hQ2_B0L hh_B0L hz4_B0L
  have hV_0 : V ≤ U0L := hV_01.trans inf_le_left
  have hψ_inc0 : ψ.comp inc0_01 = (HodgeComputer.CechDeRham.secRes sX hV_0).comp e0L.symm.toAlgHom := by
    apply AlgHom.ext; intro x
    change HodgeComputer.CechDeRham.secRes sX hV_01 (e01L.symm (inc0_01 x)) = _
    rw [← he01_left x, e01L.symm_apply_apply, dvr_secRes_comp_apply]; rfl
  have hGinv1_eq : Ginv1 = ψ (inc0_01 (z0B0L 1)) ^ (6 - wt5 i) * Ginv0 := by
    let U_g := Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' (0 : Fin 4).castSucc) ⊓
      Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' (1 : Fin 4).castSucc)
    have hVU : V ≤ ιL ⁻¹ᵁ U_g := fun _ hx => ⟨hV_G0 hx, hV_G1 hx⟩
    have hcc := congrArg (HodgeComputer.CechDeRham.secPullback hιL hVU)
      (GInvSec_chart_change hH'_hom i 1 0 inf_le_right inf_le_left)
    rw [map_mul, map_pow, ← GInvSec_res hH'_hom i 1 inf_le_right le_rfl,
      ← GInvSec_res hH'_hom i 0 inf_le_left le_rfl, dvr_secPullback_secRes, dvr_secPullback_secRes] at hcc
    have hlam : HodgeComputer.CechDeRham.secPullback hιL hVU (secOf hH'_hom 0 (inf_le_left.trans (basicOpen_gk_le_Z hH'_hom i 0))
        (Z_hom H' (1 : Fin 4).castSucc) (Z_hom_mem H' (1 : Fin 4).castSucc)) = ψ (inc0_01 (z0B0L 1)) := by
      rw [← secOf_res hH'_hom 0 (inf_le_left.trans (basicOpen_gk_le_Z hH'_hom i 0)) le_rfl, dvr_secPullback_secRes,
        ← dvr_secRes_secPullback hιL hV_0 hU0L_Z0, hpull0_secOf (Z_hom H' (1 : Fin 4).castSucc) (Z_hom_mem H' (1 : Fin 4).castSucc),
        evalCyclic_Z_hom]
      exact (AlgHom.congr_fun hψ_inc0 (z0B0L 1)).symm
    rwa [hlam] at hcc
  have hR1_sc : inc1_01 (dvrRVal M z1B1L) = S_B01L ^ 6 * inc0_01 (dvrRVal M z0B0L) := by
    rw [hR0_eq, hR1_eq, map_mul inc1_01, map_mul inc0_01, hscale_01_K hP4'_hom, hz4_sc]
    ring
  have hB1_sc := dvr_comp_B1_scale inc0_01 inc1_01 M A' hA'_hom z0B0L z1B1L hscale_01 i
  have hG_eq : ψ (inc0_01 (evalCyclic H' z0B0L hnc0_cube (G_hom H' i))) =
      ψ (inc0_01 (dvrEvR1 z0B0L (linChangeHom MR1 g2_R1))) * ψ (inc0_01 (dvrDQ M z0B0L i)) +
      ψ (inc0_01 (dvrEvR1 z0B0L (linChangeHom MR1 A_R1) - dvrEvR1 z0B0L (linChangeHom MR1 B_R1))) * ψ (inc0_01 (dvrDh M z0B0L i)) +
      ψ (inc0_01 (3 * dvrEvR1 z0B0L (linChangeHom MR1 Q1_R1) ^ 2)) * ψ (inc0_01 (dvrDq M z0B0L i)) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [show Fin.last 4 = (4 : Fin 5) from rfl, evalCyclic_G_hom_last, hnc0_3z4,
        show (4 : Fin 5) = Fin.last 4 from rfl, dvrDQ_last, dvrDh_last, dvrDq_last]
      simp; rfl
    · rw [evalCyclic_G_hom_castSucc, hnc0_dH k]
      simp only [map_add, map_mul]; rfl
  have hinv_G0 : Ginv0 * ψ (inc0_01 (evalCyclic H' z0B0L hnc0_cube (G_hom H' i))) = 1 := by
    have hG := congrArg (HodgeComputer.CechDeRham.secPullback hιL hV_G0) (GInvSec_mul_GSec hH'_hom i 0 le_rfl)
    rw [map_mul, map_one] at hG
    have hGsec : HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GSec hH'_hom 0 (basicOpen_gk_le_Z hH'_hom i 0) i) =
        ψ (inc0_01 (evalCyclic H' z0B0L hnc0_cube (G_hom H' i))) := by
      have hres : GSec hH'_hom 0 (basicOpen_gk_le_Z hH'_hom i 0) i =
          HodgeComputer.CechDeRham.secRes (sTH hH'_hom) (basicOpen_gk_le_Z hH'_hom i 0)
            (secOf hH'_hom 0 le_rfl (G_hom H' i) (G_hom_mem hH'_hom i)) :=
        (secOf_res hH'_hom 0 _ le_rfl _ _).symm
      rw [hres, dvr_secPullback_secRes,
        ← dvr_secRes_secPullback hιL hV_0 hU0L_Z0, hpull0_secOf (G_hom H' i) (G_hom_mem hH'_hom i)]
      exact (AlgHom.congr_fun hψ_inc0 _).symm
    rwa [hGsec] at hG
  have hμV : HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc1_01) 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
      -(ψ (inc0_01 (z0B0L 1)) • HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc0_01) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)) := by
    rw [← deRhamMap_comp_app ψ inc1_01, ← deRhamMap_comp_app ψ inc0_01, hμ1_eq_01, map_neg, HodgeComputer.CechDeRham.deRhamMap_smul]
  exact overlap_b0_sub_b1_eq
    (ψ (inc0_01 (z0B0L 1))) (ψ S_B01L) (by rw [← map_mul, hTS_01, map_one])
    (ψ (inc0_01 (dvrEvR1 z0B0L (linChangeHom MR1 g2_R1))))
    (ψ (inc0_01 (dvrEvR1 z0B0L (linChangeHom MR1 A_R1) - dvrEvR1 z0B0L (linChangeHom MR1 B_R1))))
    (ψ (inc0_01 (3 * dvrEvR1 z0B0L (linChangeHom MR1 Q1_R1) ^ 2)))
    (ψ (inc0_01 A02_B0L)) (ψ (inc0_01 A03_B0L)) (ψ (inc0_01 A12_B0L)) (ψ (inc0_01 A13_B0L))
    (ψ (inc0_01 (dvrRVal M z0B0L))) (ψ (inc0_01 (dvrDtQ M z0B0L)))
    (ψ (inc0_01 (dvrDth M z0B0L))) (ψ (inc0_01 (dvrDtq M z0B0L)))
    (ψ (inc0_01 (dvrDQ M z0B0L i))) (ψ (inc0_01 (dvrDh M z0B0L i))) (ψ (inc0_01 (dvrDq M z0B0L i)))
    (ψ (inc0_01 (evalCyclic H' z0B0L hnc0_cube (G_hom H' i)))) Ginv0
    (by simpa [map_add, map_mul, map_one] using congrArg (ψ.comp inc0_01) ha_B0L)
    (by simpa [map_add, map_mul, map_pow] using congrArg (ψ.comp inc0_01) hA1_B0L)
    (by simpa [map_add, map_mul, map_zero] using congrArg (ψ.comp inc0_01) hnc0_dt)
    hG_eq hinv_G0
    (HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc0_01) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))
    (HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc1_01) 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1)) hμV
    i (ψ (inc1_01 (dvrRVal M z1B1L))) Ginv1 (ψ (inc1_01 (dvrBVec M A' 1 z1B1L i)))
    (by simpa [map_mul, map_pow] using congrArg ψ hR1_sc)
    hGinv1_eq
    (by simpa [map_add, map_mul, map_sub, map_pow] using congrArg ψ hB1_sc)

private lemma dvr_comp_htheta
    (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U0L U1L : X.Opens)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hVr_G0 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 0))
    (hVr_G1 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 1))
    {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (e01L : HodgeComputer.CechDeRham.Sec sX (U0L ⊓ U1L) ≃ₐ[K] B01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (he01_left : ∀ x : B0L, e01L (HodgeComputer.CechDeRham.secRes sX inf_le_left (e0L.symm x)) = inc0_01 x)
    (he01_right : ∀ x : B1L, e01L (HodgeComputer.CechDeRham.secRes sX inf_le_right (e1L.symm x)) = inc1_01 x)
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (hz0_0 : z0B0L 0 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hR0_eq : dvrRVal M z0B0L = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4' * z0B0L 4)
    (hR1_eq : dvrRVal M z1B1L = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P4' * z1B1L 4)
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
    (c23_0 c31_0 c12_0 : B0L) (c23_1 c30_1 c02_1 : B1L)
    (hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1)
    (hz4_sc : inc1_01 (z1B1L 4) = inc1_01 (z1B1L 0) ^ 2 * inc0_01 (z0B0L 4))
    (hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (hscale_01_K : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (hμ1_eq_01 : HodgeComputer.CechDeRham.deRhamMap inc1_01 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
      -(inc0_01 (z0B0L 1) • HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))) :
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
    let A02_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2)
    let A03_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3)
    let A12_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)
    let A13_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3)
    let θ_coeff_B01L : B01L :=
      inc1_01 (z1B1L 0) ^ 37 * inc0_01 ((A02_B0L * A13_B0L - A03_B0L * A12_B0L) * dvrRVal M z0B0L * dvrDth M z0B0L)
    let θ₀inf : HodgeComputer.CechDeRham.deRhamSec sX (U0L ⊓ U1L) 2 :=
      (e01L.symm θ_coeff_B01L) •
        HodgeComputer.CechDeRham.deRhamMap ((HodgeComputer.CechDeRham.secRes sX inf_le_left).comp e0L.symm.toAlgHom) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)
    HodgeComputer.CechDeRham.cechAug sX (fun r => WL r ⊓ (U0L ⊓ U1L)) (U0L ⊓ U1L) (fun _ => inf_le_right) 2 θ₀inf =
      FptCech.cechRes sX (fun _ => inf_le_inf_left _ inf_le_left) 2 0 b₀ -
      FptCech.cechRes sX (fun _ => inf_le_inf_left _ inf_le_right) 2 0 binf := by
  intro b₀ binf A02_B0L A03_B0L A12_B0L A13_B0L θ_coeff_B01L θ₀inf
  let S_B01L : B01L := inc1_01 (z1B1L 0)
  let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
  funext α
  set r := α 0
  set i := idxI (fin32Equiv r).2
  set V := HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ (U0L ⊓ U1L)) α
  have hV_01 : V ≤ U0L ⊓ U1L := (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
  have hV_0 : V ≤ U0L := hV_01.trans inf_le_left
  have hV_1 : V ≤ U1L := hV_01.trans inf_le_right
  have hV_G0 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0) :=
    ((HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (inf_le_inf_left _ inf_le_left)).trans (hVr_G0 r)
  have hV_G1 : V ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1) :=
    ((HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (inf_le_inf_left _ inf_le_right)).trans (hVr_G1 r)
  let ψ : B01L →ₐ[K] HodgeComputer.CechDeRham.Sec sX V := (HodgeComputer.CechDeRham.secRes sX hV_01).comp e01L.symm.toAlgHom
  have hψ_inc0 : ψ.comp inc0_01 = (HodgeComputer.CechDeRham.secRes sX hV_0).comp e0L.symm.toAlgHom := by
    apply AlgHom.ext; intro x
    change HodgeComputer.CechDeRham.secRes sX hV_01 (e01L.symm (inc0_01 x)) = _
    rw [← he01_left x, e01L.symm_apply_apply, dvr_secRes_comp_apply]; rfl
  have hψ_inc1 : ψ.comp inc1_01 = (HodgeComputer.CechDeRham.secRes sX hV_1).comp e1L.symm.toAlgHom := by
    apply AlgHom.ext; intro x
    change HodgeComputer.CechDeRham.secRes sX hV_01 (e01L.symm (inc1_01 x)) = _
    rw [← he01_right x, e01L.symm_apply_apply, dvr_secRes_comp_apply]; rfl
  let Ginv0 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G0 (GInvSec hH'_hom i 0 le_rfl)
  let Ginv1 : HodgeComputer.CechDeRham.Sec sX V := HodgeComputer.CechDeRham.secPullback hιL hV_G1 (GInvSec hH'_hom i 1 le_rfl)
  have hmain := dvr_comp_htheta_main (hP4'_hom := hP4'_hom) M A' hA'_hom hA'_eq ιL hιL U0L U1L V hU0L_Z0 i hV_01 hV_G0 hV_G1
    e0L e01L inc0_01 inc1_01 he01_left z0B0L z1B1L hz0_0 hQ2_B0L hh_B0L hz4_B0L hR0_eq hR1_eq
    hnc0_cube hnc0_dt hnc0_dH hnc0_3z4 hpull0_secOf c23_0 c31_0 c12_0 c23_1 c30_1 c02_1
    hTS_01 hz4_sc hscale_01 hscale_01_K hμ1_eq_01
  have hV_V0 : V ≤ HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α := fun x hx =>
    (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun k => inf_le_inf_left (WL (α k)) inf_le_left (HodgeComputer.CechDeRham.opensInter_le _ α k hx)
  have hV_V1 : V ≤ HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α := fun x hx =>
    (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun k => inf_le_inf_left (WL (α k)) inf_le_right (HodgeComputer.CechDeRham.opensInter_le _ α k hx)
  have hL0 : ((HodgeComputer.CechDeRham.secRes sX hV_01).comp
      ((HodgeComputer.CechDeRham.secRes sX inf_le_left).comp e0L.symm.toAlgHom)) = ψ.comp inc0_01 := by
    rw [hψ_inc0]; apply AlgHom.ext; intro x; exact dvr_secRes_comp_apply sX hV_01 inf_le_left (e0L.symm x)
  have hR0 : ((HodgeComputer.CechDeRham.secRes sX hV_V0).comp
      ((HodgeComputer.CechDeRham.secRes sX ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U0L) α 0).trans inf_le_right)).comp e0L.symm.toAlgHom)) = ψ.comp inc0_01 := by
    rw [hψ_inc0]; apply AlgHom.ext; intro x
    exact dvr_secRes_comp_apply sX hV_V0 ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U0L) α 0).trans inf_le_right) (e0L.symm x)
  have hR1 : ((HodgeComputer.CechDeRham.secRes sX hV_V1).comp
      ((HodgeComputer.CechDeRham.secRes sX ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U1L) α 0).trans inf_le_right)).comp e1L.symm.toAlgHom)) = ψ.comp inc1_01 := by
    rw [hψ_inc1]; apply AlgHom.ext; intro x
    exact dvr_secRes_comp_apply sX hV_V1 ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U1L) α 0).trans inf_le_right) (e1L.symm x)
  have hc_eq : HodgeComputer.CechDeRham.secRes sX hV_01 (e01L.symm θ_coeff_B01L) =
      ψ S_B01L ^ 37 * (ψ (inc0_01 A02_B0L) * ψ (inc0_01 A13_B0L) - ψ (inc0_01 A03_B0L) * ψ (inc0_01 A12_B0L)) *
        ψ (inc0_01 (dvrRVal M z0B0L)) * ψ (inc0_01 (dvrDth M z0B0L)) := by
    change ψ θ_coeff_B01L = _
    simp only [θ_coeff_B01L, map_mul, map_pow, map_sub]; ring
  have hres_G0 : HodgeComputer.CechDeRham.secRes sX hV_V0
      (HodgeComputer.CechDeRham.secPullback hιL ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U0L) α 0).trans (hVr_G0 r)) (GInvSec hH'_hom i 0 le_rfl)) = Ginv0 := by
    rw [dvr_secRes_secPullback]
  have hres_G1 : HodgeComputer.CechDeRham.secRes sX hV_V1
      (HodgeComputer.CechDeRham.secPullback hιL ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U1L) α 0).trans (hVr_G1 r)) (GInvSec hH'_hom i 1 le_rfl)) = Ginv1 := by
    rw [dvr_secRes_secPullback]
  have hres_R0 : HodgeComputer.CechDeRham.secRes sX hV_V0
      (HodgeComputer.CechDeRham.secRes sX ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U0L) α 0).trans inf_le_right) (e0L.symm (dvrRVal M z0B0L))) =
      ψ (inc0_01 (dvrRVal M z0B0L)) := by rw [dvr_secRes_comp_apply]; exact (AlgHom.congr_fun hψ_inc0 _).symm
  have hres_B0 : HodgeComputer.CechDeRham.secRes sX hV_V0
      (HodgeComputer.CechDeRham.secRes sX ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U0L) α 0).trans inf_le_right) (e0L.symm (dvrBVec M A' 0 z0B0L i))) =
      ψ (inc0_01 (dvrBVec M A' 0 z0B0L i)) := by rw [dvr_secRes_comp_apply]; exact (AlgHom.congr_fun hψ_inc0 _).symm
  have hres_B0' : ψ (inc0_01 (dvrBVec M A' 0 z0B0L i)) =
      ψ (inc0_01 A02_B0L) * (ψ (inc0_01 (dvrDtQ M z0B0L)) * ψ (inc0_01 (dvrDh M z0B0L i)) -
        ψ (inc0_01 (dvrDth M z0B0L)) * ψ (inc0_01 (dvrDQ M z0B0L i))) +
      ψ (inc0_01 A03_B0L) * (ψ (inc0_01 (dvrDth M z0B0L)) * ψ (inc0_01 (dvrDq M z0B0L i)) -
        ψ (inc0_01 (dvrDtq M z0B0L)) * ψ (inc0_01 (dvrDh M z0B0L i))) := by
    simp only [dvrBVec, map_add, map_mul, map_sub]; rfl
  have hres_R1 : HodgeComputer.CechDeRham.secRes sX hV_V1
      (HodgeComputer.CechDeRham.secRes sX ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U1L) α 0).trans inf_le_right) (e1L.symm (dvrRVal M z1B1L))) =
      ψ (inc1_01 (dvrRVal M z1B1L)) := by rw [dvr_secRes_comp_apply]; exact (AlgHom.congr_fun hψ_inc1 _).symm
  have hres_B1 : HodgeComputer.CechDeRham.secRes sX hV_V1
      (HodgeComputer.CechDeRham.secRes sX ((HodgeComputer.CechDeRham.opensInter_le (fun r => WL r ⊓ U1L) α 0).trans inf_le_right) (e1L.symm (dvrBVec M A' 1 z1B1L i))) =
      ψ (inc1_01 (dvrBVec M A' 1 z1B1L i)) := by rw [dvr_secRes_comp_apply]; exact (AlgHom.congr_fun hψ_inc1 _).symm
  have h_lhs : HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hV_01) 2 θ₀inf =
      (ψ S_B01L ^ 37 * (ψ (inc0_01 A02_B0L) * ψ (inc0_01 A13_B0L) - ψ (inc0_01 A03_B0L) * ψ (inc0_01 A12_B0L)) *
        ψ (inc0_01 (dvrRVal M z0B0L)) * ψ (inc0_01 (dvrDth M z0B0L))) •
        HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc0_01) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) := by
    dsimp only [θ₀inf]
    rw [HodgeComputer.CechDeRham.deRhamMap_smul, deRhamMap_comp_app, hL0, hc_eq]
  have h_b0 : HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hV_V0) 2 (b₀ α) =
      (-(ψ (inc0_01 (dvrRVal M z0B0L)) * Ginv0 *
        (ψ (inc0_01 A02_B0L) * (ψ (inc0_01 (dvrDtQ M z0B0L)) * ψ (inc0_01 (dvrDh M z0B0L i)) -
          ψ (inc0_01 (dvrDth M z0B0L)) * ψ (inc0_01 (dvrDQ M z0B0L i))) +
        ψ (inc0_01 A03_B0L) * (ψ (inc0_01 (dvrDth M z0B0L)) * ψ (inc0_01 (dvrDq M z0B0L i)) -
          ψ (inc0_01 (dvrDtq M z0B0L)) * ψ (inc0_01 (dvrDh M z0B0L i)))))) •
        HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc0_01) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) := by
    dsimp only [b₀]
    rw [HodgeComputer.CechDeRham.deRhamMap_smul, deRhamMap_comp_app]
    exact deRham_smul_congr (by rw [map_neg, map_mul, map_mul, hres_R0, hres_G0, hres_B0, hres_B0']) hR0
  have h_b1 : HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hV_V1) 2 (binf α) =
      (ψ (inc1_01 (dvrRVal M z1B1L)) * Ginv1 * ψ (inc1_01 (dvrBVec M A' 1 z1B1L i))) •
        HodgeComputer.CechDeRham.deRhamMap (ψ.comp inc1_01) 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) := by
    dsimp only [binf]
    rw [HodgeComputer.CechDeRham.deRhamMap_smul, deRhamMap_comp_app]
    exact deRham_smul_congr (by rw [map_mul, map_mul, hres_R1, hres_G1, hres_B1]) hR1
  change HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hV_01) 2 θ₀inf =
    HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hV_V0) 2 (b₀ α) -
    HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sX hV_V1) 2 (binf α)
  rw [h_lhs, h_b0, h_b1]
  exact hmain.symm

private theorem regHThetaBundle_proof : RegHThetaBundle where
  dvr_comp_htheta := @dvr_comp_htheta

end RegHThetaProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegHThetaBundle :=
  FptGlobalOneForm.regHThetaBundle_proof
