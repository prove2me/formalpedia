-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Main.gp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:45.669188+00:00
-- url     : https://prove2.me/submissions/5ed546d9-1a6f-4a1d-8e34-5286ae43e4aa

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
import Theorems.hex_7a.hex_2b.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_phi_gp_zero
import Theorems.hex_35.hex_8b.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_giso_dN
import Theorems.hex_a0.hex_c6.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_subsingleton_dN
import Theorems.hex_7e.hex_13.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_subsingleton_mcast
import Theorems.hex_fe.hex_9a.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_phiN_mcast
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_symm
import Theorems.hex_6b.hex_fe.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_phiN
import Theorems.hex_82.hex_6d.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_mcast
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_CompanionTheory_LeibOrd_subsingleton_of_giso
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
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
theorem _root_.solution (hPhi : PhiGP k) (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∀ (a j m n : ℕ) (ρ : GRep k m) (τ : MRep k a) (h : m + a = n + j), a < j → IsSmooth ρ.ρ → IsSmooth τ.ρ →
      Subsingleton (dN ψ j (mcast h (prodGPn ρ τ))).V := by
  intro a
  induction a with
  | zero =>
    intro j m n ρ τ h hj hρ hτ
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e : m + 0 = n + j := by omega
    have h2 : (m + 1) + 0 = (m + 0) + 1 := by omega
    show Subsingleton (dN ψ j (phiN ψ (mcast h (prodGPn ρ τ)))).V
    rw [phiN_mcast ψ _ h h2 e]
    exact subsingleton_dN ψ j (subsingleton_mcast e (phi_gp_zero ψ hc h1 ρ τ h2 hρ hτ))
  | succ a ih =>
    intro j m n ρ τ h hj hρ hτ
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have e : m + a = n + j := by omega
    have h2 : m + (a + 1) = (m + a) + 1 := by omega
    have s1 := hPhi ψ hc h1 m a ρ τ hρ hτ
    have s2 : MIso (phiN ψ (mcast h (prodGPn ρ τ))) (mcast e (prodGPn ρ (phiN ψ τ))) := by
      rw [phiN_mcast ψ _ h h2 e]
      exact miso_mcast e s1
    have := ih j m n ρ (phiN ψ τ) e (by omega) hρ (isSmooth_phiN ψ hτ)
    exact subsingleton_of_giso (giso_symm (giso_dN ψ j s2))
end GlobalTheory.CompanionTheory.LeibOrd.Main
