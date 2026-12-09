-- Prove2me | solution 1 for Formalism.L2.Col.twIdx_ok_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:37:18.305828+00:00
-- url     : https://prove2.me/submissions/85c41616-b7f6-4cc4-b9be-4f2b428e6581

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Theorems.hex_a4.hex_e5.Thm_Formalism_L2_Col_twIdx_h_g
import Theorems.hex_0f.hex_71.Thm_Formalism_L2_Col_twIdx_levQ_zero
import Theorems.hex_13.hex_c8.Thm_Formalism_L2_Col_twIdx_levQ_pos
import Theorems.hex_0a.hex_5e.Thm_Formalism_L2_Col_twIntAt_pow_inv
import Theorems.hex_e1.hex_7e.Thm_Formalism_L2_Col_twSt_chrOk
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_30.hex_12.Thm_Formalism_L2_Col_closedLevels_by_entries_holds
import Theorems.hex_1b.hex_43.Thm_Formalism_L2_Col_colLevSym_zero
import Theorems.hex_04.hex_5a.Thm_Formalism_L2_Col_ocbChrGLoc_holds
import Theorems.hex_5d.hex_fb.Thm_Formalism_L2_Col_ocbGrpGLoc_holds
import Theorems.hex_fc.hex_f3.Thm_Formalism_L2_Col_ookE1at_indep
import Theorems.hex_2d.hex_77.Thm_Formalism_L2_Col_ookLast
import Theorems.hex_70.hex_9d.Thm_Formalism_L2_Col_ookPsiInv
import Theorems.hex_31.hex_0b.Thm_Formalism_L2_Col_ookPsiInvX
import Theorems.hex_f4.hex_e9.Thm_Formalism_L2_Col_ookPsiSuppX
import Theorems.hex_25.hex_04.Thm_Formalism_L2_Col_ookXiInv
import Theorems.hex_b5.hex_98.Thm_Formalism_L2_Col_ookXiSupp
import Theorems.hex_ef.hex_d9.Thm_Formalism_L2_Col_psiAt_sym
import Theorems.hex_71.hex_b5.Thm_Formalism_L2_Col_twNext_inj
import Theorems.hex_4b.hex_2d.Thm_Formalism_L2_Col_twNext_nonvan
import Theorems.hex_74.hex_7f.Thm_Formalism_L2_Col_twNext_surj
import Theorems.hex_7e.hex_fb.Thm_Formalism_L2_Col_twNonVanG
import Theorems.hex_64.hex_fa.Thm_Formalism_L2_Col_twNormAt_all
import Theorems.hex_a6.hex_e9.Thm_Formalism_L2_Col_twSt_bdd
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Col_twSt_h_g
import Theorems.hex_e0.hex_3b.Thm_Formalism_L2_Col_twSt_int
import Theorems.hex_ec.hex_d2.Thm_Formalism_L2_Col_twSt_last
import Theorems.hex_1c.hex_dc.Thm_Formalism_L2_Col_twSt_le
import Theorems.hex_66.hex_0b.Thm_Formalism_L2_Col_twSt_succ_le
import Theorems.hex_fe.hex_e1.Thm_Formalism_L2_Col_twSurjG
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
open Classical
variable (Ch sel mu cst m2)
namespace Formalism.L2.Col
theorem _root_.solution (hB : OcbBase Ch sel mu cst m2) (hs : cst.sharp = true) (G : ChGlob X R.m)
    {e : Fin R.m → X.Tau → ℚ} {eta : Formalism.L2.Host.HChar X.E} (hT : Ch.Tied G.σ₀ e G.mu0 eta)
    (hxi : XiUnitAt (rowSG Pr sel mu) G.xi0) (hwe : cst.WeilTied G.σ₀ G.xi0)
    (hmQ : ∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
      cst.muq (i + 1) P = (((Ch.muVal ⟨i, h⟩ P.1)⁻¹ * (qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ) : X.K))
    (hmG : ∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → ∀ qu : X.Eˣ, (qu : X.E) = (qOf P.1 : X.E) →
      G.σ₀ (cst.muq (i + 1) P) = (((G.mu0 ⟨i, h⟩).locK P.1 qu : ℂˣ) : ℂ)⁻¹ * G.σ₀ ((((qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ)) : X.K))
    (hA : R.m ≤ cst.A) (hB1 : 1 ≤ cst.B)
    (hDQ : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P)
    (hDQ' : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * (R.m - 1) + 1 ≤ cst.D P)
    (hQG : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1)
    (hF : TwFinQ X Pr R cst.sharp) (hN : TwNormDC Ch sel mu cst m2) (hC : TwChrQ Ch sel mu cst m2) (hZ : TwZeroQ Ch sel mu cst)
    (hAn : TwAnQ Ch sel mu cst m2) :
    (twIdx Ch sel mu cst m2).Ok Ch sel mu cst G m2 := by
  have hm := hB.hm
  have hX := hB.hX
  have hPr := hB.hPr
  have hNall : ∀ i, i < m2 → TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i) := twNormAt_all hN hd
  have hψ : ∀ (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → ∀ a, IntAt P.1 a → cst.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a) :=
    fun P hP a ha => hB.psi0 P a hP ha
  obtain ⟨hc', hc, -, -, -, -⟩ := ookLast (R := R) hm
  have hΛ := closedLevels_by_entries_holds X Pr R Ch m2 hm
  have hGG := ocbGrpGLoc_holds Ch sel mu cst m2
  have hCG := ocbChrGLoc_holds Ch sel mu cst m2
  have hq0 : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → (qOf P.1 : X.E) ≠ 0 := fun P hP => by
    exact_mod_cast (ciQOf_prime hPr hP).ne_zero
  let c1 : LocCst X (rowSG Pr sel mu) := { cst with B := 1 }
  have hE1 : ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → E1at Ch sel mu cst i P 1 1 = E1at Ch sel mu c1 i P 1 1 :=
    fun i hi P hP => ookE1at_indep Ch sel mu hX hPr c1 hs hm hi P hP (hψ P hP) G.σ₀ hA (le_refl 1) hA hB1
  have hXi : ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → XiAt Ch sel mu cst i P 1 1 = XiAt Ch sel mu c1 i P 1 1 :=
    fun i hi P hP => by
      funext y
      show _ * E1at Ch sel mu cst i P 1 1 y = _ * E1at Ch sel mu c1 i P 1 1 y
      rw [hE1 i hi P hP]
  exact
    { hm := hm
      cst_ok := hB.cst_ok
      xiUnitAtPrime := hxi
      weil := hwe
      muqQ := hmQ
      muqG := hmG
      mu0G := fun j => (hT.mu0 j).atg
      psi0 := fun P a hP ha => hB.psi0 P a hP ha
      deep := fun A' B' hA' hB' i hi al be P => by
        by_cases hG : P.1 ∈ Pr.vGs
        · rw [twIdx_h_g hG, twIdx_h_g hG]
          exact ookE1at_indep Ch sel mu hX hPr cst hs hm hi P hG (hψ P hG) G.σ₀ hA hB1 (le_trans hA hA') (le_trans hB1 hB')
        · exact hAn.deep A' B' hA' hB' i hi P hG _ _ (twSt_bdd hNall i al P hG) (twSt_bdd hNall (i + 1) be P hG)
      zero_uniq := ⟨(), fun _ => rfl⟩
      zero_h := fun _ _ => rfl
      zero_G := fun _ => colLevSym_zero Ch
      zero_Q := fun b => twIdx_levQ_zero b
      last_uniq := by
        show ∃ b : (twSt Ch sel mu cst m2 (m2 + 1)).β, ∀ b', b' = b
        rw [twSt_last]
        exact ⟨(), fun _ => rfl⟩
      last_h := by
        show ∀ (b : (twSt Ch sel mu cst m2 (m2 + 1)).β) P, (twSt Ch sel mu cst m2 (m2 + 1)).h b P = 1
        rw [twSt_last]
        intro _ _
        rfl
      nonvan := fun i hi => by
        have K := fun b P => twNext_nonvan (hNall i hi) b P
        rw [← twSt_succ_le Ch sel mu cst (show i + 1 ≤ m2 by omega)] at K
        exact K
      inj := fun i hi b b' H => by
        have K := fun b b' H => twNext_inj (hNall i hi) b b' H
        rw [← twSt_succ_le Ch sel mu cst (show i + 1 ≤ m2 by omega)] at K
        exact K b b' H
      surj := fun i hi hh hs' hb H => by
        have hfin : ∀ P, (twCSet Ch sel mu cst (twSt Ch sel mu cst m2 i) P).Finite := fun P =>
          (hF (i + 1) P.1 (Finset.mem_sdiff.1 P.2).2 (hd (twRow P) (Finset.mem_sdiff.1 P.2).2)).subset (fun D ⟨h, hD, hc⟩ => ⟨h, hD, hc.1⟩)
        have K := fun hh hs' hb H => twNext_surj (hNall i hi) hfin (fun al P hP => twSt_h_g Ch sel mu cst m2 i al P hP)
          (fun P hP h hsh H => twSurjG G.σ₀ hB hi P hP h hsh H) (fun P hP => twNonVanG G.σ₀ hB hi P hP) hh hs' hb H
        rw [← twSt_succ_le Ch sel mu cst (show i + 1 ≤ m2 by omega)] at K
        exact K hh hs' hb H
      stabG := fun j b P hP => by
        rw [twIdx_h_g hP]
        exact Subgroup.one_mem _
      depthG := hB.depthG
      depthQ := hDQ
      depthQ' := hDQ'
      boundQ := fun j b P hP => twSt_bdd hNall j b P hP
      psiSupp := fun al P x₀ y' h i => by
        by_cases hG : P.1 ∈ Pr.vGs
        · rw [if_pos hG, pow_one]
          rw [twIdx_h_g hG] at h
          exact (psiAt_sym Ch sel mu cst hc' hc hs P hG x₀ y' h i).1
        · rw [if_neg hG]
          exact hAn.psiSupp P hG _ (twSt_bdd hNall m2 al P hG) x₀ y' h i
      psiInv := fun al P x₀ y' z hz => by
        by_cases hG : P.1 ∈ Pr.vGs
        · rw [twIdx_h_g hG]
          exact ookPsiInv Ch sel mu hX hPr cst hs hm P hG x₀ y' z fun i => by
            have h1 := hz i
            rwa [if_pos hG, pow_zero, inv_one, one_mul] at h1
        · exact hAn.psiInv P hG _ (twSt_bdd hNall m2 al P hG) x₀ y' z fun i => by
            have h1 := hz i
            rwa [if_neg hG] at h1
      xiSupp := fun i hi al be P x h s l => by
        by_cases hG : P.1 ∈ Pr.vGs
        · rw [twIdx_h_g hG, twIdx_h_g hG] at h
          exact ookXiSupp Ch sel mu cst hs hm hi P hG x h s l
        · exact hAn.xiSupp i hi P hG _ _ (twSt_bdd hNall i al P hG) (twSt_bdd hNall (i + 1) be P hG) x h s l
      xiInv := fun i hi al be P x z hz => by
        by_cases hG : P.1 ∈ Pr.vGs
        · rw [twIdx_h_g hG, twIdx_h_g hG, hXi i hi P hG]
          exact ookXiInv Ch sel mu hX hPr c1 hs hm hi P hG (hψ P hG) G.σ₀ hA rfl x z fun s l =>
            twIntAt_pow_inv hB1 (hq0 P hG) (hz s l)
        · exact hAn.xiInv i hi P hG _ _ (twSt_bdd hNall i al P hG) (twSt_bdd hNall (i + 1) be P hG) x z hz
      psiSuppX := fun al P x₀ y' h s l => by
        by_cases hG : P.1 ∈ Pr.vGs
        · rw [twIdx_h_g hG] at h
          exact ookPsiSuppX Ch sel mu cst hs hm P hG x₀ y' h s l
        · exact hAn.psiSuppX P hG _ (twSt_bdd hNall m2 al P hG) x₀ y' h s l
      psiInvX := fun al P x₀ z y' hz => by
        by_cases hG : P.1 ∈ Pr.vGs
        · rw [twIdx_h_g hG]
          exact ookPsiInvX Ch sel mu hX hPr c1 hs hm P hG rfl x₀ z y' fun s l => twIntAt_pow_inv hB1 (hq0 P hG) (hz s l)
        · exact hAn.psiInvX P hG _ (twSt_bdd hNall m2 al P hG) x₀ z y' hz
      int := fun j b P => twSt_int hs hNall j b P
      grpQ := fun j b P => by
        have hP : P.1 ∉ Pr.vGs := hQG P.1 P.2
        cases j with
        | zero =>
          rw [twIdx_levQ_zero]
          exact (Subgroup.subgroupOf_eq_top.2 (hZ ⟨P.1, Finset.mem_union_right _ P.2⟩ hP).1).symm
        | succ j' =>
          rw [twIdx_levQ_pos (Nat.succ_ne_zero j')]
          rfl
      chrQ := fun j b P g r hr hx => by
        have hP : P.1 ∉ Pr.vGs := hQG P.1 P.2
        cases j with
        | zero =>
          have e : ((((twIdx Ch sel mu cst m2).levQ 0 b P).lam g : X.Kˣ) : X.K) = 1 := rfl
          rw [e]
          exact ((hZ ⟨P.1, Finset.mem_union_right _ P.2⟩ hP).2 r hr).symm
        | succ j' =>
          have hok := twSt_chrOk hNall hC (j' + 1) b ⟨P.1, Finset.mem_union_right _ P.2⟩ hP (hd _ hP) (Nat.succ_ne_zero j')
          show (((twLam Ch sel mu cst (j' + 1) ⟨P.1, Finset.mem_union_right _ P.2⟩
            ((twSt Ch sel mu cst m2 (j' + 1)).h b ⟨P.1, Finset.mem_union_right _ P.2⟩)) g : X.Kˣ) : X.K) = _
          rw [twLam, dif_pos hok]
          exact twChiVal_eq hok hr hx
      grpG := fun j b w hbar => by
        have hj := twSt_le Ch sel mu cst m2 j b
        rw [twIdx_h_g (P := ⟨w.1, Finset.mem_union_left _ w.2⟩) w.2]
        exact (hΛ.H j hj w hbar).trans (hGG hB j hj w hbar).symm
      chrG := fun j b w hbar g r hr hg hred => by
        have hj := twSt_le Ch sel mu cst m2 j b
        rw [twIdx_h_g (P := ⟨w.1, Finset.mem_union_left _ w.2⟩) w.2] at hr ⊢
        exact (hΛ.lam j hj w hbar).trans (hCG hB j hj w hbar.1 g r hr hg hred).symm }
end Formalism.L2.Col
