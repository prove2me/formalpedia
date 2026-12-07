-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Main.gp_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:41.182163+00:00
-- url     : https://prove2.me/submissions/43d40427-36a2-46b5-8590-918fbe79ac52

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
import Theorems.hex_35.hex_8b.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_giso_dN
import Theorems.hex_fe.hex_9a.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_phiN_mcast
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_trans
import Theorems.hex_6b.hex_fe.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_phiN
import Theorems.hex_82.hex_6d.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_mcast
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
theorem _root_.solution (hPsi : PsiGP k) (hPhi : PhiGP k) (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∀ (j n m : ℕ) (ρ : GRep k m) (τ : MRep k (n + j)) (N : ℕ) (hN : m + n = N) (h : m + (n + j) = N + j),
      IsSmooth ρ.ρ → IsSmooth τ.ρ → GIso (dN ψ j (mcast h (prodGPn ρ τ))) ((ρ.prod (dN ψ j τ)).cast hN) := by
  intro j
  induction j with
  | zero =>
    intro n m ρ τ N hN h hρ hτ
    subst hN
    exact hPsi m n ρ τ hρ hτ
  | succ j ih =>
    intro n m ρ τ N hN h hρ hτ
    subst hN
    have h2 : m + (n + (j + 1)) = (m + (n + j)) + 1 := by omega
    have e : m + (n + j) = (m + n) + j := by omega
    have s1 := hPhi ψ hc h1 m (n + j) ρ τ hρ hτ
    have s2 : MIso (phiN ψ (mcast h (prodGPn ρ τ))) (mcast e (prodGPn ρ (phiN ψ τ))) := by
      rw [phiN_mcast ψ _ h h2 e]
      exact miso_mcast e s1
    exact giso_trans (giso_dN ψ j s2) (ih n m ρ (phiN ψ τ) _ rfl e hρ (isSmooth_phiN ψ hτ))
end GlobalTheory.CompanionTheory.LeibOrd.Main
