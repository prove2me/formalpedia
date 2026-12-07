-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Main.main_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:39.355617+00:00
-- url     : https://prove2.me/submissions/a359b25a-a621-4993-8ffd-e2dbc725764a

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExactStatement
import Definitions.hex_4a.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphismStatement
import Definitions.hex_15.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiPreservesIsomorphismStatement
import Definitions.hex_a0.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivialStatement
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZeroStatement
import Definitions.hex_b5.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroLeftStatement
import Definitions.hex_27.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRightStatement
import Definitions.hex_e5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIsoStatement
import Definitions.hex_27.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistProductDistributesStatement
import Definitions.hex_a2.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistTwistAddStatement
import Definitions.hex_00.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiltrationStatement
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Theorems.hex_2a.hex_0f.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_of_mext
import Theorems.hex_c7.hex_85.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_restriction_product_left_trivial
import Theorems.hex_42.hex_d3.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_restriction_product_right_trivial
import Theorems.hex_a8.hex_a5.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_dN
import Theorems.hex_35.hex_8b.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_giso_dN
import Theorems.hex_1b.hex_f5.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_gcast
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_prod
import Theorems.hex_b1.hex_e9.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_gp_iso
import Theorems.hex_a7.hex_9f.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_gp_zero
import Theorems.hex_eb.hex_09.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_pg_chain
import Theorems.hex_3b.hex_0f.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_rp_to_rf
import Theorems.hex_d3.hex_cd.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_zp_to_zf
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_1d.hex_d0.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_mono
import Theorems.hex_5b.hex_89.Thm_GlobalTheory_CompanionTheory_LeibOrd_chain_top
import Theorems.hex_09.hex_63.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_refl
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_symm
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_trans
import Theorems.hex_7a.hex_f2.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_gres
import Theorems.hex_3c.hex_64.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_mcast
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_prodGPn
import Theorems.hex_cb.hex_0b.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_prodPGn
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_mext
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_94.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_LeibOrd_chain_top__efa541cbbe92
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
open GlobalTheory.CompanionTheory.LeibOrd.Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.Main
theorem _root_.solution (hRes : ResSeq k) (hPsi : PsiGP k) (hPhi : PhiGP k) (hPsiPG : PsiPG k) (hPhiPG : PhiPG k)
    (hPhiPG0 : PhiPG0 k) (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (ℓ r t n : ℕ) (hn : r + t = n + ℓ) (π₁ : GRep k r) (π₂ : GRep k t) (s₁ : IsSmooth π₁.ρ) (s₂ : IsSmooth π₂.ρ) :
    Chain (RF ψ π₁ π₂ ℓ) (ZF r t ℓ) 0 (ℓ + 1) (dG ψ ℓ ((π₁.prod π₂).cast hn)) := by
  cases ℓ with
  | zero =>
    obtain rfl : n = r + t := by omega
    have top : Top (RF ψ π₁ π₂ 0) (ZF r t 0) 0 ((π₁.prod π₂).cast hn) :=
      Or.inl ⟨_, ⟨0, r, t, rfl, rfl, rfl, rfl, giso_refl _⟩, giso_refl _⟩
    exact chain_top' top 0 (by intro c; omega)
  | succ j =>
    show Chain _ _ 0 (j + 1 + 1) (dN ψ j (gres ((π₁.prod π₂).cast hn)))
    rcases r with _ | r <;> rcases t with _ | t
    · omega
    · obtain rfl : t = n + j := by omega
      have e : 0 + (n + j) = n + j := by omega
      have s := restriction_product_left_trivial π₁ π₂ hn e s₁ s₂
      have top : Top (RF ψ π₁ π₂ (j + 1)) (ZF 0 (n + j + 1) (j + 1)) 0 (dN ψ j (gres ((π₁.prod π₂).cast hn))) := by
        refine Or.inl ⟨_, ?_, giso_trans (giso_dN ψ j s)
          (gp_iso hPsi hPhi ψ hc h1 j n 0 π₁ (gres π₂) n (by omega) e s₁ (isSmooth_gres s₂))⟩
        exact ⟨j + 1, 0, n, by omega, rfl, rfl, by omega, giso_refl _⟩
      have c2 := chain_top' top (j + 1) (by intro c h3 _; unfold ZF; omega)
      rwa [show 0 + 1 + (j + 1) = j + 1 + 1 by omega] at c2
    · have e : r + 0 = n + j := by omega
      have s := restriction_product_right_trivial π₁ π₂ hn e s₁ s₂
      have c1 := (pg_chain hPsi hPhi hPsiPG hPhiPG hPhiPG0 ψ hc h1 j r 0 n (gres π₁) π₂ e (isSmooth_gres s₁) s₂).mono
        (R' := RF ψ π₁ π₂ (j + 1)) (Z' := ZF (r + 1) 0 (j + 1))
        (fun c A hA => rp_to_rf ψ π₁ π₂ A hA) (fun c hZ => zp_to_zf hZ)
      exact Chain.skip (a := 0) (by unfold ZF; omega) (giso_symm (giso_dN ψ j s)) c1
    · have e0 : r + t + 1 = n + j := by omega
      have e1 : r + (t + 1) = n + j := by omega
      have e2 : (r + 1) + t = n + j := by omega
      have hx := hRes r t (n + j) e0 π₁ π₂ s₁ s₂
      have ses := ses_dN ψ hc j (isSmooth_mcast _ (isSmooth_prodPGn _ _))
        (isSmooth_gres (isSmooth_gcast _ (isSmooth_prod _ _))) (isSmooth_mcast _ (isSmooth_prodGPn _ _)) (ses_of_mext hx)
      have c1 := (pg_chain hPsi hPhi hPsiPG hPhiPG hPhiPG0 ψ hc h1 j r (t + 1) n (gres π₁) π₂ e1 (isSmooth_gres s₁) s₂).mono
        (R' := RF ψ π₁ π₂ (j + 1)) (Z' := ZF (r + 1) (t + 1) (j + 1))
        (fun c A hA => rp_to_rf ψ π₁ π₂ A hA) (fun c hZ => zp_to_zf hZ)
      have top : Top (RF ψ π₁ π₂ (j + 1)) (ZF (r + 1) (t + 1) (j + 1)) 0
          (dN ψ j (mcast e2 (prodGPn π₁ (gres π₂)))) := by
        by_cases hj : j ≤ t
        · obtain ⟨t, rfl⟩ : ∃ t', t = t' + j := ⟨t - j, by omega⟩
          have hN : r + 1 + t = n := by omega
          refine Or.inl ⟨_, ?_, gp_iso hPsi hPhi ψ hc h1 j t (r + 1) π₁ (gres π₂) n hN e2 s₁ (isSmooth_gres s₂)⟩
          exact ⟨j + 1, r + 1, t, by omega, rfl, rfl, hN, giso_refl _⟩
        · refine Or.inr ⟨?_, gp_zero hPhi ψ hc h1 t j (r + 1) n π₁ (gres π₂) e2 (by omega) s₁ (isSmooth_gres s₂)⟩
          unfold ZF; omega
      exact chain_top ses top c1
end GlobalTheory.CompanionTheory.LeibOrd.Main
