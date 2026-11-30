-- Prove2me | solution 1 for GlobalTheory.T.twisted_jacquet_phi_minus_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:17.874196+00:00
-- url     : https://prove2.me/submissions/ca9aa57f-085a-40cb-a5b3-dd43cbc66822

import Mathlib
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_7d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquivStatement
import Theorems.hex_9b.hex_34.Thm_GlobalTheory_CompanionTheory_BZMirStep_phiMinus_twJacquet_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (m n : ℕ), n ≤ m → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Mir k (m + 1)) V), Nonempty (TwJacquet (phiMinus k ψ τ) (derUnipM k m n) (derCharM k ψ m n) ≃ₗ[ℂ] TwJacquet τ (derUnipM k (m + 1) n) (derCharM k ψ (m + 1) n)) := by
  first | exact @GlobalTheory.CompanionTheory.BZMirStep.phiMinus_twJacquet_equiv | exact GlobalTheory.CompanionTheory.BZMirStep.phiMinus_twJacquet_equiv | (intros; apply GlobalTheory.CompanionTheory.BZMirStep.phiMinus_twJacquet_equiv <;> assumption)
end _root_.GlobalTheory.T
