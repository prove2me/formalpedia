-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_omega30
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:56:50.283766+00:00
-- url     : https://prove2.me/submissions/f28c88d5-d250-4806-9de7-8dc04d1e7001

import Definitions.hex_14.hex_db.Def_HodgeComputerFPT_GysinBindCup_Cov80

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma secPullback_RSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (RSec genericH_isHomogeneous P4_test_isHomogeneous k hU) =
      secRes sU1xTK hk (RRect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.secPullback_RSec k hU hWU hk
private lemma secPullback_GInvSec_mul_GRect (i : Fin 5) (k : Fin 4)
    {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH i * Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (GInvSec genericH_isHomogeneous i k hU) *
        secRes sU1xTK hk (GRect k i) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.secPullback_GInvSec_mul_GRect i k hU hWU hk
private lemma deRhamMap_secPullback_PhiForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 3
        (FptCechOmegaLift.PhiForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i)).1 =
      phiFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.deRhamMap_secPullback_PhiForm k hU hWU hk i
private lemma deRhamMap_secPullback_ThetaForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i j : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 2
        (FptCechOmegaLift.ThetaForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i j)).1 =
      thetaFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.deRhamMap_secPullback_ThetaForm k hU hWU hk i j
private lemma open80_inf_rectOpen_eq_basicOpen (rb : Fin 5 × Fin 16) (k0 : Fin 4) :
    open80 rb ⊓ rectOpen k0 = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
      (coordRect k0 (idxK rb.2) * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.open80_inf_rectOpen_eq_basicOpen rb k0

private lemma secPullback_secRes_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U V : Y.Opens} (hUV : V ≤ U) {W : X.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (x : Sec sY U) :
    secPullback hf hWV (secRes sY hUV x) =
      secPullback hf (hWV.trans (Scheme.Hom.preimage_mono f hUV)) x := by
  change (Y.presheaf.map (homOfLE hUV).op ≫ f.appLE V W hWV).hom x =
    (f.appLE U W (hWV.trans (Scheme.Hom.preimage_mono f hUV))).hom x
  rw [Scheme.Hom.map_appLE]

private lemma secRes_secPullback_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {W V : X.Opens} (hWU : W ≤ f ⁻¹ᵁ U) (hVW : V ≤ W) (x : Sec sY U) :
    secRes sX hVW (secPullback hf hWU x) = secPullback hf (hVW.trans hWU) x := by
  change (f.appLE U W hWU ≫ X.presheaf.map (homOfLE hVW).op).hom x =
    (f.appLE U V (hVW.trans hWU)).hom x
  rw [Scheme.Hom.appLE_map]

lemma tkOpen4_eq_basicOpen_Z (k : Fin 4) :
    (tkOpen4 k : (THScheme genericH_isHomogeneous).Opens) =
      letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc) := by
  fin_cases k <;> rfl

private lemma cov80_inter_le_preimage_cov16 {q : ℕ} (β : Fin (q + 1) → Fin 80) :
    opensInter cov80.open_ β ≤ π₂TH ⁻¹ᵁ opensInter cov16_TK.open_ (ρ80_16 ∘ β) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  rw [mem_opensInter] at hx
  intro m
  exact hρ80_16 (β m) (hx m)

lemma omega80_30_res_val {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 1 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β) :
    ∃ c : Sec sU1xTK W,
      (deRhamSecRes sU1xTK hWβ 3 (omega80 3 0 ⟨rfl⟩ β)).1 =
        c • phiFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)))
          (idxI (e80.symm (β 0)).2) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let a0 := idxI (e80.symm (β 0)).2
  let U0 : (THScheme genericH_isHomogeneous).Opens := opensInter cov16_TK.open_ (ρ80_16 ∘ β)
  let U : (THScheme genericH_isHomogeneous).Opens := U0 ⊓ tkOpen4 k0
  have hU_le_U0 : U ≤ U0 := inf_le_left
  have hU_k0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (Z_hom FptSymbols.genericH k0.castSucc) := by
    rw [← tkOpen4_eq_basicOpen_Z k0]; exact inf_le_right
  have hβ_U0 : opensInter cov80.open_ β ≤ π₂TH ⁻¹ᵁ U0 := cov80_inter_le_preimage_cov16 β
  have hW_U : W ≤ π₂TH ⁻¹ᵁ U := by
    change W ≤ π₂TH ⁻¹ᵁ (U0 ⊓ tkOpen4 k0)
    rw [Scheme.Hom.preimage_inf]
    refine le_inf (hWβ.trans hβ_U0) ?_
    change W ≤ π₂TH ⁻¹ᵁ tkOpen4 k0
    rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]; exact hk0
  have hU_0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH k0.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous a0 k0 (idxK (e80.symm (β 0)).2)
      (hU_le_U0.trans (opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0)) hU_k0
  let tau0 : deRhamSec (sTH genericH_isHomogeneous) U0 3 :=
    omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      3 0 ⟨rfl⟩ (ρ80_16 ∘ β)
  have hpb_orig : omega80 3 0 ⟨rfl⟩ β = deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 3 tau0 := rfl
  have hcomm : (secRes sU1xTK hWβ).comp (secPullback π₂TH_comp_sTH hβ_U0) =
      (secPullback π₂TH_comp_sTH hW_U).comp (secRes (sTH genericH_isHomogeneous) hU_le_U0) := by
    ext x
    exact (secRes_secPullback_cup π₂TH_comp_sTH hβ_U0 hWβ x).trans
      (secPullback_secRes_cup π₂TH_comp_sTH hU_le_U0 hW_U x).symm
  have h1 := LinearMap.congr_fun (deRhamMap_comp (secRes sU1xTK hWβ)
    (secPullback π₂TH_comp_sTH hβ_U0) 3) tau0
  have h2 := LinearMap.congr_fun (deRhamMap_comp (secPullback π₂TH_comp_sTH hW_U)
    (secRes (sTH genericH_isHomogeneous) hU_le_U0) 3) tau0
  have hres_tau : deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 3 tau0 =
      tauSec genericH_isHomogeneous P4_test_isHomogeneous a0 k0 hU_0 := by
    have h0 : U0 ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH (idxK (e80.symm (β 0)).2).castSucc) :=
      opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0
    change deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 3
      (tauSec genericH_isHomogeneous P4_test_isHomogeneous a0 (idxK (e80.symm (β 0)).2) h0) = _
    rw [tauSec_res]
    exact tauSec_chart_change genericH_isHomogeneous P4_test_isHomogeneous a0
      k0 (idxK (e80.symm (β 0)).2) hU_0 (hU_le_U0.trans h0)
  refine ⟨secPullback π₂TH_comp_sTH hW_U
    (-(dRSec genericH_isHomogeneous P4_test_isHomogeneous k0 (hU_0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 k0)) a0 *
        GInvSec genericH_isHomogeneous a0 k0 hU_0 ^ 2 -
      RSec genericH_isHomogeneous P4_test_isHomogeneous k0 (hU_0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 k0)) *
        dGSec genericH_isHomogeneous k0 (hU_0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 k0)) a0 a0 *
        GInvSec genericH_isHomogeneous a0 k0 hU_0 ^ 3)), ?_⟩
  rw [hpb_orig]
  change (((deRhamMap (secRes sU1xTK hWβ) 3).comp (deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 3)) tau0).1 = _
  rw [← h1, hcomm, h2, LinearMap.comp_apply]
  change (deRhamMap (secPullback π₂TH_comp_sTH hW_U) 3
      (deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 3 tau0)).1 = _
  rw [hres_tau]
  unfold tauSec
  rw [deRhamMap_smul, SetLike.val_smul, deRhamMap_secPullback_PhiForm k0 _ hW_U hk0 a0]

end FptGysinBindCup

end

theorem solution : FptGysinBindCup.GysinBindCupCov80Omega30Bundle where
  omega80_30_res_val := FptGysinBindCup.omega80_30_res_val
