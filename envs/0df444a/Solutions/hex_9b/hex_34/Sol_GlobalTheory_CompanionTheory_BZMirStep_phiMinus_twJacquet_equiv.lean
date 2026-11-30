-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirStep.phiMinus_twJacquet_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:20.33361+00:00
-- url     : https://prove2.me/submissions/c9c498cb-8103-4605-a10d-8fde49c01d0a

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Theorems.hex_b0.hex_34.Thm_GlobalTheory_CompanionTheory_BZMirStep_twJacquet_twAct_equiv
import Theorems.hex_57.hex_11.Thm_GlobalTheory_CompanionTheory_BZMirStep_MirUin_step
import Theorems.hex_de.hex_38.Thm_GlobalTheory_CompanionTheory_BZMirStep_levi_step
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_CompanionTheory_BZMirStep_derUnipM_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirStep
namespace GlobalTheory.CompanionTheory.BZMirStep
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (m n : ℕ), n ≤ m → ∀ (V : Type) [AddCommGroup V]
    [Module ℂ V] (τ : Representation ℂ (Mir k (m + 1)) V),
    Nonempty (TwJacquet (phiMinus k ψ τ) (derUnipM k m n) (derCharM k ψ m n) ≃ₗ[ℂ]
      TwJacquet τ (derUnipM k (m + 1) n) (derCharM k ψ (m + 1) n)) := by
  intro k _ _ _ _ ψ m n hnm V _ _ τ
  exact twJacquet_twAct_equiv τ (MirUin k (m + 1)) (mirChar k ψ m) _ (levi_stab ψ m) (derUnipM k m n)
    (derCharM k ψ m n) (derUnipM k (m + 1) n) (derCharM k ψ (m + 1) n) (MirUin_step ψ hnm) (levi_step ψ hnm)
    (derUnipM_decomp hnm)
end GlobalTheory.CompanionTheory.BZMirStep
