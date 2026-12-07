-- Prove2me | solution 1 for UpperTheory.WildA.tabBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:23.424836+00:00
-- url     : https://prove2.me/submissions/04e35a27-76de-4ebe-a731-c1dcd2c42d6b

import Mathlib
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_b7.hex_75.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbIop
import Definitions.hex_4b.hex_3d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbJet
import Definitions.hex_b4.hex_ad.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_TabBd
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_87.hex_9d.Thm_Formalism_L2_Th1_F_Universal_IsU_sum
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_EvenTheta_BddSer_mul
import Theorems.hex_5a.hex_2c.Thm_GlobalTheory_EvenTheta_IntSer_mul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_5f.hex_48.Thm_GlobalTheory_HeckeVal_norm_le_one_of_isIntegral
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_e1.hex_b4.Thm_GlobalTheory_NormSum_KernelAt_Bd_mul
import Theorems.hex_38.hex_55.Thm_GlobalTheory_NormSum_KernelAt_Cmb_out
import Theorems.hex_d0.hex_2c.Thm_GlobalTheory_NormSum_KernelAt_Cmb_smul
import Theorems.hex_7c.hex_06.Thm_GlobalTheory_NormSum_KernelAt_Cmb_sum
import Theorems.hex_47.hex_a0.Thm_GlobalTheory_NormSum_KernelAt_norm_le_one_of_isIntegral
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_NormSum_Term_Bd_sum
import Theorems.hex_c6.hex_07.Thm_GlobalTheory_NormSum_Term_norm_natCast_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_de.hex_9b.Thm_GlobalTheory_ProductJets_AlgLe_mul
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_ProductJets_AlgLe_sum
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_32.hex_12.Thm_PI_ExpIntWProof_Key_Fx_mul
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_7f.hex_3d.Thm_UpperTheory_WildA_cmbIop
import Theorems.hex_57.hex_62.Thm_UpperTheory_WildA_cmbJet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace UpperTheory.WildA
theorem _root_.solution :
    ∀ (D : D7), Inp D → ∀ (S : Finset ℕ) (dl : ℕ → ℝ), Letters D S dl → ∀ (cc : Ideal (𝓞 D.host.K)), cc = ⊤ → ∀ (δ t0 : ℂ), Crv D cc δ →
      GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (a b : ℕ) (e0 : VC D a b → ℂ), oddE0 D cc δ t0 a b e0 →
      ∀ (Ls : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (Lt : Submodule (𝓞 D.host.E) (Fin b → D.host.E)), SD D Ls → SD D Lt →
      ∀ (l : ℕ) [Fact l.Prime], EqAt D l Ls (stdL D a) → EqAt D l Lt (stdL D b) → ∀ k : ℕ, 0 < k → (l ∣ k → SplitIn D l) →
      ∀ (κ : ℂ) (n g : ℕ) (r : Fin n → Qbar) (s : Fin n → VC D a b), Mod1All κ → (∀ lam : Qbar →+* ℂ_[l], ‖lamC lam κ‖ = 1) →
      (∀ i, k • s i ∈ La D (tor0 D cc δ) Ls Lt) → (∀ i, IsIntegral ℤ ((k : Qbar) ^ g * r i)) →
      ∀ (lam : Qbar →+* ℂ_[l]) (mon : GL3Theta.Idx D a b →₀ ℕ),
        Term.Bd lam ((l : ℝ) ^ ((mon.degree : ℝ) * (dl l + (if l = D.host.d then 1 / 4 else 0) + (padicValNat l k : ℝ)) +
            (g : ℝ) * (padicValNat l k : ℝ)))
          (GL3Theta.applyAt0 D (MvPolynomial.monomial mon 1) fun z => κ * ∑ i, (r i : ℂ) *
            U D (tor0 D cc δ) (s i) (Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) a b) (La D (tor0 D cc δ) Ls Lt) e0) z) := by
  intro D hI S dl hL cc hcc δ t0 hC ht a b e0 he0 Ls Lt hLs hLt l _ hEs hEt k hk hsp κ n g r s hκ hκ1 hs hr lam mon
  have hp : l.Prime := Fact.out
  have hp0 : (0 : ℝ) < l := by exact_mod_cast hp.pos
  obtain ⟨β, M, hβ, hloc, hM, hMl, hcmb⟩ :=
    UpperTheory.WildA.cmbIop D hI cc hcc δ t0 hC ht a b e0 he0 Ls Lt hLs hLt l lam hEs hEt k hk
  have hv : padicValNat l (M * k) = padicValNat l k := by
    rw [padicValNat.mul hM.ne' hk.ne',
      padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.1 hMl.symm), zero_add]
  have hsp' : l ∣ M * k → SplitIn D l := fun h => hsp (hMl.symm.dvd_of_dvd_mul_left h)
  have hkn := Term.norm_natCast_inv l hk.ne'
  have hk0 : 0 < ‖(k : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hk.ne')
  have hrb : ∀ i, KernelAt.Bd lam ((l : ℝ) ^ ((g : ℝ) * (padicValNat l k : ℝ))) (r i : ℂ) := by
    intro i
    refine ⟨(r i).2, ?_⟩
    have h1 : ‖lam ((k : Qbar) ^ g * r i)‖ ≤ 1 := KernelAt.norm_le_one_of_isIntegral (by
      convert map_isIntegral_int lam (hr i) <;> exact Subsingleton.elim _ _)
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow] at h1
    rw [mul_comm, Real.rpow_mul_natCast hp0.le, ← hkn, inv_pow, ← one_div, le_div_iff₀ (pow_pos hk0 g), mul_comm]
    exact h1
  have hκb : KernelAt.Bd lam 1 κ := by
    obtain ⟨h, -⟩ := hκ
    refine ⟨h, ?_⟩
    have h1 := hκ1 lam
    rw [lamC, dif_pos h] at h1
    exact h1.le
  have hall := KernelAt.Cmb.smul hκb
    (KernelAt.Cmb.sum fun i => KernelAt.Cmb.smul (hrb i) (hcmb (s i) (hs i)))
  have h := UpperTheory.WildA.cmbJet D hI S dl hL cc hcc δ t0 hC ht a b _ l lam β hβ hloc (M * k)
    (Nat.mul_pos hM hk) hsp' _ (by positivity) _ hall mon
  rw [hv, one_mul, mul_one, ← Real.rpow_add hp0, add_comm] at h
  exact h
end UpperTheory.WildA
