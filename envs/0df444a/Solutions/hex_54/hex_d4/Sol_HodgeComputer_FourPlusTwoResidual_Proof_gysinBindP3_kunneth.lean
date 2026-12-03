-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_kunneth
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:01:23.636477+00:00
-- url     : https://prove2.me/submissions/0745aeb2-f83f-4969-9827-c28493a31d87

import Definitions.hex_8e.hex_77.Def_HodgeComputerFPT_GysinBindP3_ArtKunneth
import Theorems.hex_27.hex_8d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_bridge_avg
import Theorems.hex_40.hex_89.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_std_sum
import Theorems.hex_f1.hex_ba.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_art_kunneth

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma idOmegaU1_comp_π₁ : idOmegaU1 ≫ prodDataU1xTK.π₁ = prodDataU1xTK.π₁ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_π₁
private lemma idOmegaU1_comp_π₂ : idOmegaU1 ≫ prodDataU1xTK.π₂ = prodDataU1xTK.π₂ ≫ omegaTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_π₂
private lemma idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK
private abbrev idPiU1ProdHom : KProdHom prodDataU1xTK prodDataU1xP3 where
  fX := 𝟙 curveU1.toScheme
  fY := piTK
  fP := idPiU1
  hX := Category.id_comp _
  hY := piTK_comp_sP3
  hP := idPiU1_comp_sU1xP3
  h₁ := by rw [idPiU1_comp_π₁, Category.comp_id]
  h₂ := idPiU1_comp_π₂
private abbrev idOmegaU1ProdHom : KProdHom prodDataU1xTK prodDataU1xTK where
  fX := 𝟙 curveU1.toScheme
  fY := omegaTK
  fP := idOmegaU1
  hX := Category.id_comp _
  hY := omegaTK_comp_sTK_P3
  hP := idOmegaU1_comp_sU1xTK
  h₁ := by rw [idOmegaU1_comp_π₁, Category.comp_id]
  h₂ := idOmegaU1_comp_π₂
private lemma testNumR1P3_isHomogeneous : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, degsArt4 j) - 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_avg.testNumR1P3_isHomogeneous
private lemma bridge6Class_omega_sum_eq_neg_idPiU1_artClass (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4) :
    bridge6Class +
      H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class +
      H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7
        (H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class) =
      -(H_dR_pullback idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ 7
        (S.artClassU1xP3 testNumR1P3 (by rw [hd]; exact testNumR1P3_isHomogeneous))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_avg.bridge6Class_omega_sum_eq_neg_idPiU1_artClass S hf hd
private lemma ArtSysR1.P_mul_detA_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) : (P * S.A.det).IsHomogeneous (4 * S.N - 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_cup43.P_mul_detA_homog S P hP
private lemma r1OneFormClass_zero : r1OneFormClass 0 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_std_sum.r1OneFormClass_zero
private lemma ArtSysR1.artClassU1xP3_eq_sum_kunneth (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      ∑ e ∈ (P * S.A.det).support.attach,
        H_dR_kunnethMap prodDataU1xP3 ⟨curveU1Cover1⟩ ⟨p3StdCover⟩ ⟨rectP3Cover⟩ (1 + 6)
          (HdRTensor.single (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ sP3 ⟨p3StdCover⟩ 1 6
            (r1OneFormClass ((P * S.A.det).coeff e.1) ⊗ₜ[K]
              stdEulerClass S.hN e.1 (by
                have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_art_kunneth.artClassU1xP3_eq_sum_kunneth S P hP

theorem kunnethPushforward_natural_right {L : Type} [Field L] [CharZero L]
    {X Y Y' P P' : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Y'.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sY' : Y' ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
    {sP' : P' ⟶ Spec (CommRingCat.of L)}
    {D' : KProdData sX sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFX : F.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hY' : Nonempty (FinAffineCover Y')) (hP : Nonempty (FinAffineCover P))
    (hP' : Nonempty (FinAffineCover P')) (p d : ℕ)
    (tr' : H_dR sY' hY' (Int.ofNat d) →ₗ[L] L)
    (z : H_dR sP hP (Int.ofNat (p + d))) :
    kunnethPushforward D' hX hY' hP' p d tr' (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z) =
      kunnethPushforward D hX hY hP p d (tr'.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d))) z := by
  let t := (H_dR_kunnethEquiv D hX hY hP (p + d)).symm z
  have hz : z = H_dR_kunnethMap D hX hY hP (p + d) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + d)).apply_symm_apply z).symm
  rw [hz, H_dR_kunnethMap_natural_apply F hX hY' hP' hX hY hP (p + d) t,
    kunnethPushforward_kunnethMap, kunnethPushforward_kunnethMap]
  have hXid : H_dR_pullback F.hX hX hX (Int.ofNat p) = LinearMap.id := by
    have hsub : ∀ (f : X ⟶ X) (hf : f = 𝟙 X) (hfs : f ≫ sX = sX),
        H_dR_pullback hfs hX hX (Int.ofNat p) = LinearMap.id := fun f hf hfs => by
      subst hf; exact H_dR_pullback_id sX hX (Int.ofNat p)
    exact hsub F.fX hFX F.hX
  change (TensorProduct.rid L _) (tr'.lTensor _ (TensorProduct.map (H_dR_pullback F.hX hX hX (Int.ofNat p))
    (H_dR_pullback F.hY hY' hY (Int.ofNat d)) (t p d ⟨rfl⟩))) =
    (TensorProduct.rid L _) ((tr'.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d))).lTensor _ (t p d ⟨rfl⟩))
  rw [hXid]
  obtain ⟨v, hv⟩ : ∃ v : H_dR sX hX (Int.ofNat p) ⊗[L] H_dR sY hY (Int.ofNat d),
      v = t p d ⟨rfl⟩ := ⟨_, rfl⟩
  rw [← hv]; clear hv
  induction v using TensorProduct.inductionOn with
  | tmul u w =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, TensorProduct.rid_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Abstract `ω`-averaging pushforward identity over any char-0 field `L`. -/
theorem kunnethPushforward_of_omega_avg {L : Type} [Field L] [CharZero L]
    {X Y₁ Y₂ P₁ P₂ : Scheme.{0}} [X.IsSeparated] [Y₁.IsSeparated] [Y₂.IsSeparated]
    [P₁.IsSeparated] [P₂.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY₁ : Y₁ ⟶ Spec (CommRingCat.of L)}
    {sY₂ : Y₂ ⟶ Spec (CommRingCat.of L)} {sP₁ : P₁ ⟶ Spec (CommRingCat.of L)}
    {sP₂ : P₂ ⟶ Spec (CommRingCat.of L)}
    {D₁ : KProdData sX sY₁ sP₁} {D₂ : KProdData sX sY₂ sP₂}
    (Fω : KProdHom D₁ D₁) (hFωX : Fω.fX = 𝟙 X)
    (Fπ : KProdHom D₁ D₂) (hFπX : Fπ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY₁ : Nonempty (FinAffineCover Y₁))
    (hY₂ : Nonempty (FinAffineCover Y₂)) (hP₁ : Nonempty (FinAffineCover P₁))
    (hP₂ : Nonempty (FinAffineCover P₂))
    (tr : H_dR sY₁ hY₁ 6 →ₗ[L] L)
    (htr_omega : ∀ y : H_dR sY₁ hY₁ 6,
      tr (H_dR_pullback Fω.hY hY₁ hY₁ 6 y) = tr y)
    (b : H_dR sP₁ hP₁ 7) (a : H_dR sP₂ hP₂ 7)
    (havg : b + H_dR_pullback Fω.hP hP₁ hP₁ 7 b +
        H_dR_pullback Fω.hP hP₁ hP₁ 7 (H_dR_pullback Fω.hP hP₁ hP₁ 7 b) =
      -(H_dR_pullback Fπ.hP hP₁ hP₂ 7 a)) :
    kunnethPushforward D₁ hX hY₁ hP₁ 1 6 tr b =
      (-(1 / 3 : L)) • kunnethPushforward D₂ hX hY₂ hP₂ 1 6
        (tr.comp (H_dR_pullback Fπ.hY hY₁ hY₂ 6)) a := by
  have htr_comp_omega : tr.comp (H_dR_pullback Fω.hY hY₁ hY₁ (Int.ofNat 6)) = tr :=
    LinearMap.ext htr_omega
  let pf := kunnethPushforward D₁ hX hY₁ hP₁ 1 6 tr
  have hpf_omega : ∀ z : H_dR sP₁ hP₁ 7,
      pf (H_dR_pullback Fω.hP hP₁ hP₁ 7 z) = pf z := fun z => by
    have hnat := kunnethPushforward_natural_right Fω hFωX hX hY₁ hY₁ hP₁ hP₁ 1 6 tr z
    refine hnat.trans ?_
    change kunnethPushforward D₁ hX hY₁ hP₁ 1 6
      (tr.comp (H_dR_pullback Fω.hY hY₁ hY₁ (Int.ofNat 6))) z = pf z
    rw [htr_comp_omega]
  have hpf_avg := congrArg pf havg
  rw [map_add, map_add, map_neg, hpf_omega, hpf_omega, hpf_omega] at hpf_avg
  have hpi_nat : pf (H_dR_pullback Fπ.hP hP₁ hP₂ 7 a) =
      kunnethPushforward D₂ hX hY₂ hP₂ 1 6 (tr.comp (H_dR_pullback Fπ.hY hY₁ hY₂ 6)) a :=
    kunnethPushforward_natural_right Fπ hFπX hX hY₂ hY₁ hP₂ hP₁ 1 6 tr a
  rw [hpi_nat] at hpf_avg
  have h3 : (3 : L) • pf b = -(kunnethPushforward D₂ hX hY₂ hP₂ 1 6
      (tr.comp (H_dR_pullback Fπ.hY hY₁ hY₂ 6)) a) := by
    have hsum3 : pf b + pf b + pf b = (3 : L) • pf b := by
      rw [show (3 : L) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
    exact hsum3.symm.trans hpf_avg
  have h3ne : (3 : L) ≠ 0 := three_ne_zero
  have hscaled := congrArg ((3 : L)⁻¹ • ·) h3
  rw [smul_smul, inv_mul_cancel₀ h3ne, one_smul, smul_neg, ← neg_smul] at hscaled
  simpa only [one_div] using hscaled

/-- Abstract `ω`-averaging pushforward applied to a finite Künneth tensor sum over any char-0 field `L`,
using plain-function wrappers `applyPullbackP3` and `mkHdRLinMap` for fast kernel checking. -/
theorem kunnethPushforward_of_omega_avg_sum {L : Type} [Field L] [CharZero L]
    {X Y₁ Y₂ P₁ P₂ : Scheme.{0}} [X.IsSeparated] [Y₁.IsSeparated] [Y₂.IsSeparated]
    [P₁.IsSeparated] [P₂.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY₁ : Y₁ ⟶ Spec (CommRingCat.of L)}
    {sY₂ : Y₂ ⟶ Spec (CommRingCat.of L)} {sP₁ : P₁ ⟶ Spec (CommRingCat.of L)}
    {sP₂ : P₂ ⟶ Spec (CommRingCat.of L)}
    {D₁ : KProdData sX sY₁ sP₁} {D₂ : KProdData sX sY₂ sP₂}
    (Fω : KProdHom D₁ D₁) (hFωX : Fω.fX = 𝟙 X)
    (Fπ : KProdHom D₁ D₂) (hFπX : Fπ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY₁ : Nonempty (FinAffineCover Y₁))
    (hY₂ : Nonempty (FinAffineCover Y₂)) (hP₁ : Nonempty (FinAffineCover P₁))
    (hP₂ : Nonempty (FinAffineCover P₂))
    (trFun : H_dR sY₁ hY₁ 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY₁ hY₁ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sY₁ hY₁ 6,
      trFun (applyPullbackP3 Fω.hY hY₁ hY₁ 6 y) = trFun y)
    (b : H_dR sP₁ hP₁ 7) (a : H_dR sP₂ hP₂ 7)
    (havg : b + applyPullbackP3 Fω.hP hP₁ hP₁ 7 b +
        applyPullbackP3 Fω.hP hP₁ hP₁ 7 (applyPullbackP3 Fω.hP hP₁ hP₁ 7 b) =
      -(applyPullbackP3 Fπ.hP hP₁ hP₂ 7 a))
    {ι : Type} (s : Finset ι)
    (u : ι → H_dR sX hX 1) (v : ι → H_dR sY₂ hY₂ 6) (c : ι → L)
    (ha_sum : a = ∑ e ∈ s, H_dR_kunnethMap D₂ hX hY₂ hP₂ (1 + 6)
      (HdRTensor.single sX hX sY₂ hY₂ 1 6 (u e ⊗ₜ[L] v e)))
    (htr_pi : ∀ e ∈ s, trFun (applyPullbackP3 Fπ.hY hY₁ hY₂ 6 (v e)) = c e) :
    kunnethPushforward D₁ hX hY₁ hP₁ 1 6 (mkHdRLinMap hY₁ 6 trFun htr_add htr_smul) b =
      (-(1 / 3 : L)) • ∑ e ∈ s, c e • u e := by
  have h1 := kunnethPushforward_of_omega_avg Fω hFωX Fπ hFπX hX hY₁ hY₂ hP₁ hP₂
    (mkHdRLinMap hY₁ 6 trFun htr_add htr_smul) htr_omega b a havg
  rw [h1, ha_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [kunnethPushforward_single_tmul, LinearMap.comp_apply]
  exact congrArg (· • u e) (htr_pi e he)

/-- **Master Pushforward Theorem:**
For any Artinian transformation matrix `S : ArtSysR1` for `gensArtR1` (`S.f = gensArtR1, S.d = degsArt4`)
and any `ω_T`-invariant trace functional `trFun : H^6_{dR}(T_K / K) → K` whose pullback to `ℙ³_K`
evaluates `stdEulerClass S.hN e` to `δ_{e, diagExpP3 S.N}`,
the Künneth fiber pushforward of `bridge6Class` along `trFun` equals
`-(1 / 3 : K) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))`. -/
theorem kunnethPushforward_bridge6_eq_r1OneForm (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK_P3 ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0) :
    kunnethPushforward prodDataU1xTK ⟨curveU1Cover1⟩ ⟨tkCover4⟩ ⟨cov24⟩ 1 6
        (mkHdRLinMap ⟨tkCover4⟩ 6 trFun htr_add htr_smul) bridge6Class =
      (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) := by
  have hP : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) := by
    rw [hd]; exact testNumR1P3_isHomogeneous
  have htr_omega' : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 omegaTK_comp_sTK_P3 ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := htr_omega
  have htr_pi' : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (applyPullbackP3 piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0 := htr_pi
  have havg' : bridge6Class +
      applyPullbackP3 idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class +
      applyPullbackP3 idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7
        (applyPullbackP3 idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class) =
      -(applyPullbackP3 idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ 7
        (S.artClassU1xP3 testNumR1P3 hP)) :=
    bridge6Class_omega_sum_eq_neg_idPiU1_artClass S hf hd
  have h1 := kunnethPushforward_of_omega_avg_sum (L := K) idOmegaU1ProdHom rfl idPiU1ProdHom rfl
    ⟨curveU1Cover1⟩ ⟨tkCover4⟩ ⟨p3StdCover⟩ ⟨cov24⟩ ⟨rectP3Cover⟩
    trFun htr_add htr_smul htr_omega'
    bridge6Class (S.artClassU1xP3 testNumR1P3 hP) havg'
    (testNumR1P3 * S.A.det).support.attach
    (fun e => r1OneFormClass ((testNumR1P3 * S.A.det).coeff e.1))
    (fun e => stdEulerClass S.hN e.1 (by
      have hh := S.P_mul_detA_homog testNumR1P3 hP (MvPolynomial.mem_support_iff.mp e.2)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))
    (fun e => if e.1 = diagExpP3 S.N then (1 : K) else 0)
    (S.artClassU1xP3_eq_sum_kunneth testNumR1P3 hP)
    (fun e _ => htr_pi' e.1 _)
  rw [h1]
  congr 1
  by_cases hmem : diagExpP3 S.N ∈ (testNumR1P3 * S.A.det).support
  · rw [Finset.sum_eq_single ⟨diagExpP3 S.N, hmem⟩]
    · simp only [↓reduceIte, one_smul]
    · intro e _ hne
      have hne' : e.1 ≠ diagExpP3 S.N := fun h => hne (Subtype.ext h)
      simp only [hne', ↓reduceIte, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem, r1OneFormClass_zero]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hne' : e.1 ≠ diagExpP3 S.N := fun h => hmem (h ▸ e.2)
    simp only [hne', ↓reduceIte, zero_smul]

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3KunnethBundle where
  kunnethPushforward_natural_right := FptGysinBindP3.kunnethPushforward_natural_right
  kunnethPushforward_bridge6_eq_r1OneForm := FptGysinBindP3.kunnethPushforward_bridge6_eq_r1OneForm
