-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirDer.NonZero.exists_derivative_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:18:00.557204+00:00
-- url     : https://prove2.me/submissions/b1f33791-b212-4ccc-94d7-8c4194480015

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_7d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquivStatement
import Definitions.hex_d6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMirabolicKernelEqZeroStatement
import Definitions.hex_7e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedActionSmoothStatement
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Theorems.hex_6e.hex_46.Thm_GlobalTheory_CompanionTheory_BZMirDer_NonZero_mir_zero_eq_one
import Theorems.hex_26.hex_42.Thm_GlobalTheory_CompanionTheory_BZMirDer_NonZero_twKer_eq_bot_of_forall_eq_one
import Theorems.hex_26.hex_02.Thm_GlobalTheory_CompanionTheory_BZMirDer_NonZero_nontrivial_quot_of_not_mem
import Theorems.hex_13.hex_07.Thm_GlobalTheory_CompanionTheory_BZMirDer_NonZero_continuous_levi_comp_subtype
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_56.hex_ac.Thm_GlobalTheory_T_mirabolic_twisted_kernel_derivative_zero
import Theorems.hex_a4.hex_d5.Thm_GlobalTheory_T_smooth_mirabolic_kernel_eq_zero
import Theorems.hex_8a.hex_96.Thm_GlobalTheory_T_twisted_action_smooth
import Theorems.hex_9c.hex_96.Thm_GlobalTheory_T_twisted_jacquet_phi_minus_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirDer GlobalTheory.CompanionTheory.BZMirDer.NonZero
namespace GlobalTheory.CompanionTheory.BZMirDer.NonZero
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (hψc : Continuous ψ) (hψ : ψ ≠ 1) :
    ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Mir k m) V),
      IsSmooth τ → Nontrivial V → ∃ n ≤ m, Nontrivial (TwJacquet τ (derUnipM k m n) (derCharM k ψ m n)) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ τ _ hV
    refine ⟨0, le_rfl, ?_⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply nontrivial_quot_of_not_mem _ v
    rw [twKer_eq_bot_of_forall_eq_one τ _ _ (fun n => Subtype.ext (mir_zero_eq_one _))]
    exact hv
  | succ m ih =>
    intro V _ _ τ hτ hV
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    by_cases h1 : v ∈ twKer τ (MirUin k (m + 1)) 1
    · have hex : ∃ g : GL (Fin (m + 1)) k,
          τ (levi k (m + 1) g) v ∉ twKer τ (MirUin k (m + 1)) (mirChar k ψ m) := by
        by_contra hcon
        push_neg at hcon
        exact hv (GlobalTheory.T.smooth_mirabolic_kernel_eq_zero k ψ hψc hψ m V τ hτ v h1 hcon)
      obtain ⟨g, hg⟩ := hex
      haveI := nontrivial_quot_of_not_mem _ _ hg
      have hs : IsSmooth (phiMinus k ψ τ) :=
        GlobalTheory.T.twisted_action_smooth τ hτ _ _ _ (continuous_levi_comp_subtype m) (levi_stab ψ m)
      obtain ⟨n, hn, hnt⟩ := ih _ (phiMinus k ψ τ) hs inferInstance
      obtain ⟨e⟩ := GlobalTheory.T.twisted_jacquet_phi_minus_equiv k ψ m n hn V τ
      exact ⟨n, hn.trans (Nat.le_succ m), e.injective.nontrivial⟩
    · refine ⟨m + 1, le_rfl, ?_⟩
      apply nontrivial_quot_of_not_mem _ v
      rwa [← GlobalTheory.T.mirabolic_twisted_kernel_derivative_zero k ψ (m + 1) V τ]
end GlobalTheory.CompanionTheory.BZMirDer.NonZero
