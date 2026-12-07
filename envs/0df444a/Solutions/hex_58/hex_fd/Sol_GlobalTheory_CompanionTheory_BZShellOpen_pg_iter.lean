-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZShellOpen.pg_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:13.045496+00:00
-- url     : https://prove2.me/submissions/34c8777e-f713-4d53-a427-fdb025d6cc28

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Definitions.hex_15.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHoldsStatement
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_10.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGenericStatement
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_41.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivative
import Theorems.hex_cd.hex_a4.Thm_GlobalTheory_CompanionTheory_BZShellOpen_subsingleton_prodGPn
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d0.hex_ff.Thm_GlobalTheory_CompanionTheory_BZPhiPG_mcast_mcast
import Theorems.hex_73.hex_a7.Thm_GlobalTheory_CompanionTheory_BZPhiPG_phiN_mcast
import Theorems.hex_d7.hex_11.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_mcast_mcast
import Theorems.hex_e0.hex_9b.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_miso_iterN
import Theorems.hex_fe.hex_9a.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_phiN_mcast
import Theorems.hex_2a.hex_0f.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_of_mext
import Theorems.hex_7e.hex_13.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_subsingleton_mcast
import Theorems.hex_57.hex_6d.Thm_GlobalTheory_CompanionTheory_LeibOrd_equiv_of_ses_zero
import Theorems.hex_6b.hex_fe.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_phiN
import Theorems.hex_82.hex_6d.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_mcast
import Theorems.hex_c5.hex_29.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_refl
import Theorems.hex_86.hex_22.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_symm
import Theorems.hex_18.hex_81.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_trans
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_mext
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_40.hex_39.Thm_GlobalTheory_T_phi_pg_commutation_holds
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
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShellOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.CompanionTheory.LeibOrd.Main
namespace GlobalTheory.CompanionTheory.BZShellOpen
theorem _root_.solution (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∀ (j n t : ℕ) (τ : MRep k (n + j)) (σ : GRep k (t + 1)) (N : ℕ) (hN : n + (t + 1) = N)
      (h : (n + j) + (t + 1) = N + j), IsSmooth τ.ρ → IsSmooth σ.ρ →
      (∀ (i n' : ℕ) (e : n + j = n' + i), i < j → Subsingleton (dN ψ i (mcast e τ)).V) →
        MIso (iterN ψ j (mcast h (prodPGn τ σ))) (mcast hN (prodPGn (iterN ψ j τ) σ)) := by
  intro j
  induction j with
  | zero =>
    intro n t τ σ N hN h hτ hσ _
    subst hN
    exact miso_refl _
  | succ j ih =>
    intro n t τ σ N hN h hτ hσ hv
    subst hN
    have e : (n + j) + (t + 1) = (n + (t + 1)) + j := by omega
    have h2 : (n + j + 1) + (t + 1) = ((n + j) + t + 1) + 1 := by omega
    have e0 : (n + j) + t + 1 = (n + (t + 1)) + j := by omega
    have hext := GlobalTheory.T.phi_pg_commutation_holds k ψ hc h1 (n + j) t τ σ hτ hσ
    have hz : Subsingleton (psiN τ).V := hv 0 (n + (j + 1)) rfl (by omega)
    haveI : Subsingleton (mcast (by omega : (n + j + 1) + t = (n + j) + t + 1) (prodGPn (psiN τ) (gres σ))).V :=
      subsingleton_mcast _ (subsingleton_prodGPn _ _ hz)
    obtain ⟨q⟩ := equiv_of_ses_zero (ses_of_mext hext)
    have s2 : MIso (phiN ψ (mcast h (prodPGn τ σ))) (mcast e (prodPGn (phiN ψ τ) σ)) := by
      rw [phiN_mcast ψ _ h h2 e0]
      have := miso_mcast e0 (miso_symm (⟨q⟩ : MIso _ _))
      rwa [mcast_mcast] at this
    refine miso_trans (miso_iterN ψ j s2) (ih n t (phiN ψ τ) σ _ rfl e (isSmooth_phiN ψ hτ) hσ ?_)
    intro i n' e' hi
    have e'' : n + (j + 1) = n' + (i + 1) := by omega
    have h3 : Subsingleton (dN ψ i (phiN ψ (mcast e'' τ))).V := hv (i + 1) n' e'' (by omega)
    rwa [phiN_mcast ψ τ e'' rfl e'] at h3
end GlobalTheory.CompanionTheory.BZShellOpen
