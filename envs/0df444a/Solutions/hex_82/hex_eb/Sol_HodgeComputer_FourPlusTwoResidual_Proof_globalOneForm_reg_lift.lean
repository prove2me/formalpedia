-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_lift
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:57:03.517518+00:00
-- url     : https://prove2.me/submissions/db91c2cd-7afd-419a-8ffe-8e36805069ac

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_03.hex_65.Def_HodgeComputerFPT_GlobalOneForm_RegBundleLift
import Theorems.hex_4a.hex_7d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_chart0
import Theorems.hex_94.hex_d1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_chart1
import Theorems.hex_ba.hex_07.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_htheta

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegLiftProof

private abbrev dvr_comp_hb0 := @RegChart0Bundle.dvr_comp_hb0 HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart0

private abbrev dvr_comp_hbinf := @RegChart1Bundle.dvr_comp_hbinf HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart1

private abbrev dvr_comp_hmu1_eq_01 := @RegChart1Bundle.dvr_comp_hmu1_eq_01 HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart1

private abbrev dvr_comp_htheta := @RegHThetaBundle.dvr_comp_htheta HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_htheta

private lemma dvr_comp_B1L_eqs
    {M_fld B0L B1L B01L : Type} [Field M_fld] [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K M_fld] [Algebra LGamma M_fld] [IsScalarTower K LGamma M_fld]
    [Algebra K B0L] [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    [Algebra K B1L] [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    [Algebra K B01L] [Algebra LGamma B01L] [IsScalarTower K LGamma B01L]
    (valB0L : B0L →ₐ[LGamma] M_fld) (valB1L : B1L →ₐ[LGamma] M_fld) (valB01L : B01L →ₐ[LGamma] M_fld)
    (hvalB1L_inj : Function.Injective valB1L) (hvalB01L_inj : Function.Injective valB01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (hinc0 : ∀ x, valB01L (inc0_01 x) = valB0L x) (hinc1 : ∀ x, valB01L (inc1_01 x) = valB1L x)
    (M : Matrix (Fin 4) (Fin 4) K)
    (TM SM u₂ u₃ : M_fld) (hTS_M : TM * SM = 1)
    (z0M z1M : Fin 5 → M_fld)
    (hz0M : z0M = ![1, TM, u₂, u₃, -MvPolynomial.aeval ![1, TM, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))])
    (hz1M : z1M = ![SM, 1, SM * u₂, SM * u₃, SM ^ 2 * z0M 4])
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (hz0B0L : ∀ s, valB0L (z0B0L s) = z0M s) (hz1B1L : ∀ s, valB1L (z1B1L s) = z1M s)
    (hQ2_M : MvPolynomial.aeval ![1, TM, u₂, u₃] (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_M : MvPolynomial.aeval ![1, TM, u₂, u₃] (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0) :
    let ML := M.map (algebraMap K LGamma)
    (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom ML Q2_L) = 0) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom ML h_L) = 0) ∧
    (z1B1L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1))) ∧
    (∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P)) ∧
    (∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P)) := by
  intro ML
  have hv0 : (⇑valB0L ∘ fun j : Fin 4 => z0B0L j.castSucc) = fun j : Fin 4 => z0M j.castSucc :=
    funext fun j => hz0B0L j.castSucc
  have hv1 : (⇑valB1L ∘ fun j : Fin 4 => z1B1L j.castSucc) = fun j : Fin 4 => z1M j.castSucc :=
    funext fun j => hz1B1L j.castSucc
  have hz0_base : (fun j : Fin 4 => z0M j.castSucc) = ![1, TM, u₂, u₃] := by
    subst hz0M; funext j; fin_cases j <;> rfl
  have hsc_vec : ∀ j : Fin 4, z1M j.castSucc = SM * z0M j.castSucc := fun j => by
    subst hz1M; subst hz0M; fin_cases j <;> simp [hTS_M, mul_comm SM TM]
  have hSM0 : valB01L (inc1_01 (z1B1L 0)) = SM := by
    rw [hinc1, hz1B1L 0, hz1M]; rfl
  have hQ2_hom : (linChangeHom ML Q2_L).IsHomogeneous 2 := isHomogeneous_linChangeHom ML (polyQ2_isHomogeneous _)
  have hh_hom : (linChangeHom ML h_L).IsHomogeneous 3 := isHomogeneous_linChangeHom ML (polyCurveH_isHomogeneous _)
  have hQ1_hom : (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)).IsHomogeneous 2 :=
    isHomogeneous_linChangeHom ML ((polyQ1_isHomogeneous _).map r1ToLGamma)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hvalB1L_inj
    rw [map_zero, algHom_aeval_apply, hv1]
    have hsc := aeval_homog_scale (K := LGamma) (AlgHom.id LGamma M_fld)
      (fun j => z1M j.castSucc) (fun j => z0M j.castSucc) SM hsc_vec hQ2_hom
    dsimp only [AlgHom.id_apply] at hsc
    rw [hsc, hz0_base, hQ2_M, mul_zero]
  · apply hvalB1L_inj
    rw [map_zero, algHom_aeval_apply, hv1]
    have hsc := aeval_homog_scale (K := LGamma) (AlgHom.id LGamma M_fld)
      (fun j => z1M j.castSucc) (fun j => z0M j.castSucc) SM hsc_vec hh_hom
    dsimp only [AlgHom.id_apply] at hsc
    rw [hsc, hz0_base, hh_M, mul_zero]
  · apply hvalB1L_inj
    rw [map_neg, algHom_aeval_apply, hv1, hz1B1L 4]
    have hsc := aeval_homog_scale (K := LGamma) (AlgHom.id LGamma M_fld)
      (fun j => z1M j.castSucc) (fun j => z0M j.castSucc) SM hsc_vec hQ1_hom
    dsimp only [AlgHom.id_apply] at hsc
    rw [hsc, hz0_base, hz1M, hz0M]
    simp only [Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, ML, mul_neg]
  · intro d P hP
    apply hvalB01L_inj
    rw [hinc1, map_mul, map_pow, hSM0, hinc0, algHom_aeval_apply, algHom_aeval_apply, hv0, hv1]
    exact aeval_homog_scale (K := LGamma) (AlgHom.id LGamma M_fld)
      (fun j => z1M j.castSucc) (fun j => z0M j.castSucc) SM hsc_vec hP
  · intro d P hP
    apply hvalB01L_inj
    let v0K : B0L →ₐ[K] M_fld := valB0L.restrictScalars K
    let v1K : B1L →ₐ[K] M_fld := valB1L.restrictScalars K
    rw [hinc1, map_mul, map_pow, hSM0, hinc0]
    change v1K (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
      SM ^ d * v0K (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P)
    rw [algHom_aeval_apply, algHom_aeval_apply]
    have hv0K : (⇑v0K ∘ fun j : Fin 4 => z0B0L j.castSucc) = fun j : Fin 4 => z0M j.castSucc := hv0
    have hv1K : (⇑v1K ∘ fun j : Fin 4 => z1B1L j.castSucc) = fun j : Fin 4 => z1M j.castSucc := hv1
    rw [hv0K, hv1K]
    exact aeval_homog_scale (K := K) (AlgHom.id K M_fld)
      (fun j => z1M j.castSucc) (fun j => z0M j.castSucc) SM hsc_vec hP

/-- Abstract construction of the `TwoOpenLift` on the generic fiber of `integralP1GlueData`
over abstract coordinate rings `B0L`, `B1L`, `B01L`, isolating the Cech/de Rham assembly from
the DVR/fraction-field scalar towers. -/
private theorem dvr_comp_twoOpenLift
    {XL : Scheme} {sXL : XL ⟶ Spec (CommRingCat.of K)}
    {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det)
    {H' P4' : MvPolynomial (Fin 4) K}
    (hH'_hom : H'.IsHomogeneous 6) (hP4'_hom : P4'.IsHomogeneous 4)
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (hH'_eq : H' = linChangeHom M FptSymbols.genericH)
    (hP4'_eq : P4' = linChangeHom M (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2))
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (ιL : XL ⟶ THScheme hH'_hom) (hιLs : ιL ≫ sTH hH'_hom = sXL)
    (WL : Fin 32 → XL.Opens) (U0L U1L : XL.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (e0L : HodgeComputer.CechDeRham.Sec sXL U0L ≃ₐ[K] B0L)
    (e1L : HodgeComputer.CechDeRham.Sec sXL U1L ≃ₐ[K] B1L)
    (e01L : HodgeComputer.CechDeRham.Sec sXL (U0L ⊓ U1L) ≃ₐ[K] B01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (he01_left : ∀ x : B0L, e01L (HodgeComputer.CechDeRham.secRes sXL inf_le_left (e0L.symm x)) = inc0_01 x)
    (he01_right : ∀ x : B1L, e01L (HodgeComputer.CechDeRham.secRes sXL inf_le_right (e1L.symm x)) = inc1_01 x)
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (hz0_0 : z0B0L 0 = 1) (hz1_1 : z1B1L 1 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hQ2_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B1L : z1B1L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0)
    (hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0)
    (hpull0_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιLs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
        e0L.symm (evalCyclic H' z0B0L hnc0_cube f))
    (hpull1_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιLs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
        e1L.symm (evalCyclic H' z1B1L hnc1_cube f))
    (hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1)
    (hdt_eq : inc1_01 (algebraMap LGamma B1L tParamL) = inc0_01 (algebraMap LGamma B0L tParamL))
    (hz2_sc : inc1_01 (z1B1L 2) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 2))
    (hz3_sc : inc1_01 (z1B1L 3) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 3))
    (hz4_sc : inc1_01 (z1B1L 4) = inc1_01 (z1B1L 0) ^ 2 * inc0_01 (z0B0L 4))
    (hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (hscale_01_K : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (cL : HodgeComputer.CechDeRham.cechObj sXL WL 2 1)
    (hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιLs (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))) :
    ∃ (c23_0 c31_0 c12_0 : B0L) (L_lift : FptCech.TwoOpenLift sXL U0L U1L WL 2 cL),
      (c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
        c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
        c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1) ∧
      HodgeComputer.CechDeRham.deRhamMap (e01L.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL (fun _ hx => hx))) 2 L_lift.θ₀inf =
        dvrDeRhamSmul (inc1_01 (z1B1L 0) ^ 37 * inc0_01 ((MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2) *
            MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3) -
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3) *
            MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)) *
          dvrRVal M z0B0L * dvrDth M z0B0L))
          (HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)) := by
  let ML := M.map (algebraMap K LGamma)
  let Q2' := linChangeHom ML Q2_L
  let h' := linChangeHom ML h_L
  obtain ⟨c23_0, c31_0, c12_0, hunit_0_raw⟩ := exists_unit_jac23_combo_of_smooth_curve
    (isHomogeneous_linChangeHom ML (polyQ2_isHomogeneous _))
    (isHomogeneous_linChangeHom ML (polyCurveH_isHomogeneous _))
    0 (fun j => z0B0L j.castSucc) hz0_0 hQ2_B0L hh_B0L ⟨21, smooth_linChange_C_L M hM 0⟩
  obtain ⟨c23_1, c30_1, c02_1, hunit_1_raw⟩ := exists_unit_jac23_combo_of_smooth_curve
    (isHomogeneous_linChangeHom ML (polyQ2_isHomogeneous _))
    (isHomogeneous_linChangeHom ML (polyCurveH_isHomogeneous _))
    1 (fun j => z1B1L j.castSucc) hz1_1 hQ2_B1L hh_B1L ⟨21, smooth_linChange_C_L M hM 1⟩
  have hpd_Q2 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) Q2_R1)) =
      MvPolynomial.pderiv k Q2' := fun k => by dsimp only [Q2', ML]; rw [← dvr_Q2_R1_map M, MvPolynomial.pderiv_map]
  have hpd_h : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom (M.map (algebraMap K R1)) h_R1)) =
      MvPolynomial.pderiv k h' := fun k => by dsimp only [h', ML]; rw [← dvr_h_R1_map M, MvPolynomial.pderiv_map]
  have hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1 := by
    have hq : ∀ k : Fin 4, dvrDQ M z0B0L k.castSucc = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (MvPolynomial.pderiv k Q2') :=
      fun k => by rw [dvrDQ_castSucc]; dsimp only [dvrEvR1]; rw [hpd_Q2]
    have hh_ : ∀ k : Fin 4, dvrDh M z0B0L k.castSucc = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (MvPolynomial.pderiv k h') :=
      fun k => by rw [dvrDh_castSucc]; dsimp only [dvrEvR1]; rw [hpd_h]
    change c23_0 * (dvrDQ M z0B0L (2 : Fin 4).castSucc * dvrDh M z0B0L (3 : Fin 4).castSucc -
          dvrDQ M z0B0L (3 : Fin 4).castSucc * dvrDh M z0B0L (2 : Fin 4).castSucc) +
        c31_0 * (dvrDQ M z0B0L (3 : Fin 4).castSucc * dvrDh M z0B0L (1 : Fin 4).castSucc -
          dvrDQ M z0B0L (1 : Fin 4).castSucc * dvrDh M z0B0L (3 : Fin 4).castSucc) +
        c12_0 * (dvrDQ M z0B0L (1 : Fin 4).castSucc * dvrDh M z0B0L (2 : Fin 4).castSucc -
          dvrDQ M z0B0L (2 : Fin 4).castSucc * dvrDh M z0B0L (1 : Fin 4).castSucc) = 1
    rw [hq 1, hq 2, hq 3, hh_ 1, hh_ 2, hh_ 3]
    exact hunit_0_raw
  have hunit_1 : c23_1 * (dvrDQ M z1B1L 2 * dvrDh M z1B1L 3 - dvrDQ M z1B1L 3 * dvrDh M z1B1L 2) +
      c30_1 * (dvrDQ M z1B1L 3 * dvrDh M z1B1L 0 - dvrDQ M z1B1L 0 * dvrDh M z1B1L 3) +
      c02_1 * (dvrDQ M z1B1L 0 * dvrDh M z1B1L 2 - dvrDQ M z1B1L 2 * dvrDh M z1B1L 0) = 1 := by
    have hq : ∀ k : Fin 4, dvrDQ M z1B1L k.castSucc = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (MvPolynomial.pderiv k Q2') :=
      fun k => by rw [dvrDQ_castSucc]; dsimp only [dvrEvR1]; rw [hpd_Q2]
    have hh_ : ∀ k : Fin 4, dvrDh M z1B1L k.castSucc = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (MvPolynomial.pderiv k h') :=
      fun k => by rw [dvrDh_castSucc]; dsimp only [dvrEvR1]; rw [hpd_h]
    change c23_1 * (dvrDQ M z1B1L (2 : Fin 4).castSucc * dvrDh M z1B1L (3 : Fin 4).castSucc -
          dvrDQ M z1B1L (3 : Fin 4).castSucc * dvrDh M z1B1L (2 : Fin 4).castSucc) +
        c30_1 * (dvrDQ M z1B1L (3 : Fin 4).castSucc * dvrDh M z1B1L (0 : Fin 4).castSucc -
          dvrDQ M z1B1L (0 : Fin 4).castSucc * dvrDh M z1B1L (3 : Fin 4).castSucc) +
        c02_1 * (dvrDQ M z1B1L (0 : Fin 4).castSucc * dvrDh M z1B1L (2 : Fin 4).castSucc -
          dvrDQ M z1B1L (2 : Fin 4).castSucc * dvrDh M z1B1L (0 : Fin 4).castSucc) = 1
    rw [hq 0, hq 2, hq 3, hh_ 0, hh_ 2, hh_ 3]
    exact hunit_1_raw
  have hnc0 := normContact_linChange_identities M z0B0L hQ2_B0L hh_B0L hz4_B0L
  have hnc1 := normContact_linChange_identities M z1B1L hQ2_B1L hh_B1L hz4_B1L
  have hR0_eq : dvrRVal M z0B0L = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4' * z0B0L 4 := by
    rw [hP4'_eq]; rfl
  have hR1_eq : dvrRVal M z1B1L = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P4' * z1B1L 4 := by
    rw [hP4'_eq]; rfl
  have hVr_G0 : ∀ r : Fin 32,
      letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U0L ≤ ιL ⁻¹ᵁ
        Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 0) := fun r => by
    let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
    intro x hx
    exact le_basicOpen_gk_of_le hH'_hom (idxI (fin32Equiv r).2) 0 (idxK (fin32Equiv r).2)
      (U := (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2 ⊓
        Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
      inf_le_left inf_le_right ⟨hWL_cov r hx.1, hU0L_Z0 hx.2⟩
  have hVr_G1 : ∀ r : Fin 32,
      letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U1L ≤ ιL ⁻¹ᵁ
        Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 1) := fun r => by
    let _ : GradedRing (CyclicGradRing.grade K H') := CyclicGradRing.gradedRing hH'_hom
    intro x hx
    exact le_basicOpen_gk_of_le hH'_hom (idxI (fin32Equiv r).2) 1 (idxK (fin32Equiv r).2)
      (U := (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2 ⊓
        Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
      inf_le_left inf_le_right ⟨hWL_cov r hx.1, hU1L_Z1 hx.2⟩
  have hnc0_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z0B0L k.castSucc +
      (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z0B0L k.castSucc +
      (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z0B0L k.castSucc := fun k => by
    rw [hH'_eq, dvrDQ_castSucc, dvrDh_castSucc, dvrDq_castSucc]; exact hnc0.2.2.1 k
  have hnc1_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z1B1L k.castSucc +
      (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z1B1L k.castSucc +
      (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z1B1L k.castSucc := fun k => by
    rw [hH'_eq, dvrDQ_castSucc, dvrDh_castSucc, dvrDq_castSucc]; exact hnc1.2.2.1 k
  have hb₀ := dvr_comp_hb0 M (H' := H') (P4' := P4') (hH'_hom := hH'_hom) (hP4'_hom := hP4'_hom) hH'_sm A' hA'_eq
    ιL hιLs WL U0L hWL_cov hU0L_Z0 hVr_G0 e0L z0B0L hz0_0 hQ2_B0L hh_B0L hz4_B0L
    hR0_eq hnc0_cube hnc0.2.1 hnc0_dH hnc0.2.2.2
    hpull0_secOf c23_0 c31_0 c12_0 hunit_0 cL hcL
  have hbinf := dvr_comp_hbinf M (H' := H') (P4' := P4') (hH'_hom := hH'_hom) (hP4'_hom := hP4'_hom) hH'_sm A' hA'_eq
    ιL hιLs WL U1L hWL_cov hU1L_Z1 hVr_G1 e1L z1B1L hz1_1 hQ2_B1L hh_B1L hz4_B1L
    hR1_eq hnc1_cube hnc1.2.1 hnc1_dH hnc1.2.2.2
    hpull1_secOf c23_1 c30_1 c02_1 hunit_1 cL hcL
  have hμ1_eq_01 := dvr_comp_hmu1_eq_01 inc0_01 inc1_01 M A' hA'_eq z0B0L z1B1L hz0_0
    hQ2_B0L hh_B0L hz4_B0L c23_0 c31_0 c12_0 c23_1 c30_1 c02_1 hunit_0 hunit_1
    hTS_01 hdt_eq hz2_sc hz3_sc hscale_01
  have hθ := dvr_comp_htheta M (H' := H') (P4' := P4') (hH'_hom := hH'_hom) (_hP4'_hom := hP4'_hom) A' hA'_hom hA'_eq
    ιL hιLs WL U0L U1L hU0L_Z0 hVr_G0 hVr_G1 e0L e1L e01L inc0_01 inc1_01
    he01_left he01_right z0B0L z1B1L hz0_0 hQ2_B0L hh_B0L hz4_B0L
    hR0_eq hR1_eq hnc0_cube hnc0.2.1 hnc0_dH hnc0.2.2.2
    hpull0_secOf c23_0 c31_0 c12_0 c23_1 c30_1 c02_1 hTS_01 hz4_sc
    hscale_01 hscale_01_K hμ1_eq_01
  let L_lift : FptCech.TwoOpenLift sXL U0L U1L WL 2 cL :=
    ⟨_, _, _, hb₀, hbinf, hθ⟩
  refine ⟨c23_0, c31_0, c12_0, L_lift, hunit_0, ?_⟩
  dsimp only [L_lift]
  rw [HodgeComputer.CechDeRham.deRhamMap_smul, deRhamMap_comp_app]
  exact deRham_smul_congr
    (by rw [AlgHom.comp_apply, dvr_secRes_refl, AlgEquiv.coe_toAlgHom, e01L.apply_symm_apply])
    (AlgHom.ext fun x => by
      change e01L (HodgeComputer.CechDeRham.secRes sXL _ (HodgeComputer.CechDeRham.secRes sXL inf_le_left (e0L.symm x))) = inc0_01 x
      rw [dvr_secRes_comp_apply, he01_left x])

private theorem regLiftBundle_proof : RegLiftBundle where
  dvr_comp_B1L_eqs := @dvr_comp_B1L_eqs
  dvr_comp_twoOpenLift := @dvr_comp_twoOpenLift

end RegLiftProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegLiftBundle :=
  FptGlobalOneForm.regLiftBundle_proof
