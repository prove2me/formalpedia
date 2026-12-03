-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_lift_trace
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:59:24.485697+00:00
-- url     : https://prove2.me/submissions/d24d1c9a-50d8-4a4a-8c8b-973bb85d6c08

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_d0.hex_8d.Def_HodgeComputerFPT_GlobalOneForm_RegBundleComp
import Theorems.hex_0c.hex_e9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_trace
import Theorems.hex_82.hex_eb.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_lift
import Theorems.hex_17.hex_7e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_geom

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegLiftTraceProof

private lemma evalCyclic_val_eq {A : Type} [CommRing A] [Algebra K A]
    (H' : MvPolynomial (Fin 4) K) {z w : Fin 5 → A}
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H' = 0)
    (hw : w 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => w j.castSucc) H' = 0)
    (h : z = w) (f : CyclicGradRing K H') :
    evalCyclic H' z hz f = evalCyclic H' w hw f := by
  subst h; rfl

private abbrev dvr_comp_trace := @RegTraceBundle.dvr_comp_trace HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_trace

private abbrev dvr_comp_B1L_eqs := @RegLiftBundle.dvr_comp_B1L_eqs HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_lift

private abbrev dvr_comp_twoOpenLift := @RegLiftBundle.dvr_comp_twoOpenLift HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_lift

private abbrev evalCyclic_algHom_apply := @RegGeomBundle.evalCyclic_algHom_apply HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_geom

private theorem dvr_comp_lift_and_trace
    {XL : Scheme} {sXL : XL ⟶ Spec (CommRingCat.of K)}
    {F M_fld B0L B1L B01L : Type} [Field F] [Field M_fld] [CharZero F]
    [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K F] [Algebra K M_fld] [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma F] [Algebra LGamma M_fld]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [Algebra B01L M_fld]
    [IsScalarTower K LGamma F] [IsScalarTower K LGamma M_fld]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    [IsScalarTower LGamma F M_fld] [IsScalarTower LGamma LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K F M_fld] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K B01L M_fld]
    [FiniteDimensional F M_fld]
    (bL : Module.Basis (Fin 1) LGamma (KaehlerDifferential K LGamma))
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
    (WL : Fin 32 → XL.Opens) (U0L U1L U01L : XL.Opens)
    (h01_le : U01L ≤ U0L ⊓ U1L) (h01_ge : U0L ⊓ U1L ≤ U01L)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (e0L : HodgeComputer.CechDeRham.Sec sXL U0L ≃ₐ[K] B0L)
    (e1L : HodgeComputer.CechDeRham.Sec sXL U1L ≃ₐ[K] B1L)
    (e01L_nat : HodgeComputer.CechDeRham.Sec sXL U01L ≃ₐ[K] B01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (valB0L : B0L →ₐ[LGamma] M_fld) (valB1L : B1L →ₐ[LGamma] M_fld) (valB01L : B01L →ₐ[LGamma] M_fld)
    (hvalB0L_inj : Function.Injective valB0L) (hvalB1L_inj : Function.Injective valB1L)
    (hvalB01L_inj : Function.Injective valB01L)
    (hinc0 : ∀ x : B0L, valB01L (inc0_01 x) = valB0L x)
    (hinc1 : ∀ x : B1L, valB01L (inc1_01 x) = valB1L x)
    (hval01_alg : ∀ x : B01L, algebraMap B01L M_fld x = valB01L x)
    (he01_nat_left : ∀ x : B0L, e01L_nat (HodgeComputer.CechDeRham.secRes sXL (h01_le.trans inf_le_left) (e0L.symm x)) = inc0_01 x)
    (he01_nat_right : ∀ x : B1L, e01L_nat (HodgeComputer.CechDeRham.secRes sXL (h01_le.trans inf_le_right) (e1L.symm x)) = inc1_01 x)
    (u₂ u₃ Jinv : M_fld)
    (hTM_ne : algebraMap LGamma[X] M_fld Polynomial.X ≠ 0)
    (z0M z1M : Fin 5 → M_fld)
    (hz0M : z0M = ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃,
      -MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
        (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))])
    (hz1M : z1M = ![(algebraMap LGamma[X] M_fld Polynomial.X)⁻¹, 1,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ * u₂,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ * u₃,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ ^ 2 * z0M 4])
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (hz0B0L : ∀ s : Fin 5, valB0L (z0B0L s) = z0M s)
    (hz1B1L : ∀ s : Fin 5, valB1L (z1B1L s) = z1M s)
    (hQ2_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz0M_cube : z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0)
    (hz1M_cube : z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0)
    (hpull0_val : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      valB0L (e0L (HodgeComputer.CechDeRham.secPullback hιLs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf))) =
        evalCyclic H' z0M hz0M_cube f)
    (hpull1_val : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      valB1L (e1L (HodgeComputer.CechDeRham.secPullback hιLs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf))) =
        evalCyclic H' z1M hz1M_cube f)
    (hdt_eq : inc1_01 (algebraMap LGamma B1L tParamL) = inc0_01 (algebraMap LGamma B0L tParamL))
    (cL : HodgeComputer.CechDeRham.cechObj sXL WL 2 1)
    (hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιLs (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)))
    (hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1) :
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let vM : Fin 4 → M_fld := ![1, algebraMap F M_fld zF, u₂, u₃]
    let ML := M.map (algebraMap K LGamma)
    let numM : M_fld :=
      MvPolynomial.aeval vM ((A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) *
        linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1))
    ∃ L_lift : FptCech.TwoOpenLift sXL U0L U1L WL 2 cL,
      FptCech.deRhamTrace K F M_fld 2
        (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K B01L M_fld) 2
          (HodgeComputer.CechDeRham.deRhamMap (e01L_nat.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL h01_le)) 2 L_lift.θ₀inf)) =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * Algebra.trace F M_fld (numM * Jinv))) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) := by
  intro rL zF vM ML numM
  let TM : M_fld := algebraMap LGamma[X] M_fld Polynomial.X
  let SM : M_fld := TM⁻¹
  have hTS_M : TM * SM = 1 := mul_inv_cancel₀ hTM_ne
  have hTM_eq : TM = algebraMap F M_fld zF := IsScalarTower.algebraMap_apply LGamma[X] F M_fld Polynomial.X
  have hz0_base_TM : (⇑valB0L ∘ fun j : Fin 4 => z0B0L j.castSucc) = ![1, TM, u₂, u₃] := by
    funext j; change valB0L (z0B0L j.castSucc) = _; rw [hz0B0L, hz0M]; fin_cases j <;> rfl
  have hz0_base : (fun j : Fin 4 => valB0L (z0B0L j.castSucc)) = ![1, algebraMap F M_fld zF, u₂, u₃] := by
    rw [← hTM_eq]; exact hz0_base_TM
  have hz4_val : valB0L (z0B0L 4) =
      -MvPolynomial.aeval ![1, algebraMap F M_fld zF, u₂, u₃]
        (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) := by
    rw [hz0B0L, hz0M, ← hTM_eq]; rfl
  have hz0_0 : z0B0L 0 = 1 := hvalB0L_inj (by rw [hz0B0L, hz0M, map_one]; rfl)
  have hz1_1 : z1B1L 1 = 1 := hvalB1L_inj (by rw [hz1B1L, hz1M, map_one]; rfl)
  have hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom ML Q2_L) = 0 := by
    apply hvalB0L_inj; rw [map_zero, algHom_aeval_apply, hz0_base_TM]; exact hQ2_M
  have hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom ML h_L) = 0 := by
    apply hvalB0L_inj; rw [map_zero, algHom_aeval_apply, hz0_base_TM]; exact hh_M
  have hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) := by
    apply hvalB0L_inj; rw [map_neg, algHom_aeval_apply, hz0_base_TM, hz0B0L, hz0M]; rfl
  obtain ⟨hQ2_B1L, hh_B1L, hz4_B1L, hscale_01, hscale_01_K⟩ :=
    dvr_comp_B1L_eqs valB0L valB1L valB01L hvalB1L_inj hvalB01L_inj inc0_01 inc1_01
      hinc0 hinc1 M TM SM u₂ u₃ hTS_M z0M z1M hz0M hz1M z0B0L z1B1L hz0B0L hz1B1L hQ2_M hh_M
  have hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1 := hvalB01L_inj (by
    rw [map_mul, map_one, hinc0, hinc1, hz0B0L, hz1B1L, hz0M, hz1M]; exact hTS_M)
  have hz2_sc : inc1_01 (z1B1L 2) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 2) := hvalB01L_inj (by
    rw [map_mul, hinc0, hinc1, hinc1, hz0B0L, hz1B1L, hz1B1L, hz0M, hz1M]; rfl)
  have hz3_sc : inc1_01 (z1B1L 3) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 3) := hvalB01L_inj (by
    rw [map_mul, hinc0, hinc1, hinc1, hz0B0L, hz1B1L, hz1B1L, hz0M, hz1M]; rfl)
  have hz4_sc : inc1_01 (z1B1L 4) = inc1_01 (z1B1L 0) ^ 2 * inc0_01 (z0B0L 4) := hvalB01L_inj (by
    rw [map_mul, map_pow, hinc0, hinc1, hinc1, hz0B0L, hz1B1L, hz1B1L, hz1M]; rfl)
  have hS_M : algebraMap B01L M_fld (inc1_01 (z1B1L 0)) = (algebraMap F M_fld zF)⁻¹ := by
    rw [hval01_alg, hinc1, hz1B1L, hz1M, ← hTM_eq]; rfl
  have hval_c : ∀ x : B0L, algebraMap B01L M_fld (inc0_01 x) = valB0L x := fun x =>
    (hval01_alg (inc0_01 x)).trans (hinc0 x)
  have hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0 := by
    apply hvalB0L_inj
    rw [map_zero, map_add, map_pow]
    change valB0L (z0B0L 4) ^ 3 + (valB0L.restrictScalars K) (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H') = 0
    rw [algHom_aeval_apply, hz0B0L 4]
    have hfun : (⇑(valB0L.restrictScalars K) ∘ fun j : Fin 4 => z0B0L j.castSucc) = fun j : Fin 4 => z0M j.castSucc :=
      funext fun j => hz0B0L j.castSucc
    rw [hfun]; exact hz0M_cube
  have hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0 := by
    apply hvalB1L_inj
    rw [map_zero, map_add, map_pow]
    change valB1L (z1B1L 4) ^ 3 + (valB1L.restrictScalars K) (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H') = 0
    rw [algHom_aeval_apply, hz1B1L 4]
    have hfun : (⇑(valB1L.restrictScalars K) ∘ fun j : Fin 4 => z1B1L j.castSucc) = fun j : Fin 4 => z1M j.castSucc :=
      funext fun j => hz1B1L j.castSucc
    rw [hfun]; exact hz1M_cube
  have hpull0_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιLs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
        e0L.symm (evalCyclic H' z0B0L hnc0_cube f) := by
    intro d f hf
    apply e0L.injective
    rw [e0L.apply_symm_apply]
    apply hvalB0L_inj
    rw [hpull0_val f hf]
    have hfun : (fun s => (valB0L.restrictScalars K) (z0B0L s)) = z0M := funext hz0B0L
    have hz0M_cube' : (valB0L.restrictScalars K) (z0B0L 4) ^ 3 +
        MvPolynomial.aeval (fun j : Fin 4 => (valB0L.restrictScalars K) (z0B0L j.castSucc)) H' = 0 := by
      simpa only [AlgHom.coe_restrictScalars', hz0B0L] using hz0M_cube
    exact ((evalCyclic_val_eq H' _ _ hfun f).symm.trans
      (evalCyclic_algHom_apply (valB0L.restrictScalars K) H' z0B0L hnc0_cube hz0M_cube' f).symm)
  have hpull1_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιLs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
        e1L.symm (evalCyclic H' z1B1L hnc1_cube f) := by
    intro d f hf
    apply e1L.injective
    rw [e1L.apply_symm_apply]
    apply hvalB1L_inj
    rw [hpull1_val f hf]
    have hfun : (fun s => (valB1L.restrictScalars K) (z1B1L s)) = z1M := funext hz1B1L
    have hz1M_cube' : (valB1L.restrictScalars K) (z1B1L 4) ^ 3 +
        MvPolynomial.aeval (fun j : Fin 4 => (valB1L.restrictScalars K) (z1B1L j.castSucc)) H' = 0 := by
      simpa only [AlgHom.coe_restrictScalars', hz1B1L] using hz1M_cube
    exact ((evalCyclic_val_eq H' _ _ hfun f).symm.trans
      (evalCyclic_algHom_apply (valB1L.restrictScalars K) H' z1B1L hnc1_cube hz1M_cube' f).symm)
  let e01L : HodgeComputer.CechDeRham.Sec sXL (U0L ⊓ U1L) ≃ₐ[K] B01L :=
    (dvrSecResEquiv sXL h01_le h01_ge).trans e01L_nat
  have he01_left : ∀ x : B0L, e01L (HodgeComputer.CechDeRham.secRes sXL inf_le_left (e0L.symm x)) = inc0_01 x := fun x => by
    change e01L_nat (HodgeComputer.CechDeRham.secRes sXL h01_le (HodgeComputer.CechDeRham.secRes sXL inf_le_left (e0L.symm x))) = inc0_01 x
    rw [dvr_secRes_comp_apply]
    exact he01_nat_left x
  have he01_right : ∀ x : B1L, e01L (HodgeComputer.CechDeRham.secRes sXL inf_le_right (e1L.symm x)) = inc1_01 x := fun x => by
    change e01L_nat (HodgeComputer.CechDeRham.secRes sXL h01_le (HodgeComputer.CechDeRham.secRes sXL inf_le_right (e1L.symm x))) = inc1_01 x
    rw [dvr_secRes_comp_apply]
    exact he01_nat_right x
  obtain ⟨c23_0, c31_0, c12_0, L_lift, hunit_0, hθ⟩ :=
    dvr_comp_twoOpenLift M hM hH'_hom hP4'_hom hH'_sm hH'_eq hP4'_eq A' hA'_hom hA'_eq
      ιL hιLs WL U0L U1L hWL_cov hU0L_Z0 hU1L_Z1 e0L e1L e01L inc0_01 inc1_01
      he01_left he01_right z0B0L z1B1L hz0_0 hz1_1
      hQ2_B0L hh_B0L hz4_B0L hQ2_B1L hh_B1L hz4_B1L hnc0_cube hnc1_cube
      hpull0_secOf hpull1_secOf hTS_01 hdt_eq hz2_sc hz3_sc hz4_sc hscale_01 hscale_01_K cL hcL
  have hmap : e01L_nat.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL h01_le) =
      e01L.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL (fun _ hx => hx)) :=
    AlgHom.ext fun s => (congrArg e01L_nat (dvr_secRes_comp_apply sXL h01_le (fun _ hx => hx) s)).symm
  rw [← hmap] at hθ
  exact ⟨L_lift, dvr_comp_trace bL inc0_01 valB0L hval_c M A' hA'_eq z0B0L hz0_0
    hQ2_B0L hh_B0L hz4_B0L c23_0 c31_0 c12_0 hunit_0 u₂ u₃ Jinv (inc1_01 (z1B1L 0))
    hS_M hz0_base hz4_val hJinv_M
    (HodgeComputer.CechDeRham.deRhamMap (e01L_nat.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL h01_le)) 2 L_lift.θ₀inf) hθ⟩

private theorem regLiftTraceBundle_proof : RegLiftTraceBundle where
  dvr_comp_lift_and_trace := @dvr_comp_lift_and_trace

end RegLiftTraceProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegLiftTraceBundle :=
  FptGlobalOneForm.regLiftTraceBundle_proof
