-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rodier.PiCoinv.twKer_piTensor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:51:00.906299+00:00
-- url     : https://prove2.me/submissions/f2495175-311e-4b63-a448-df6791ab3294

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_e1.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetTensorProductEquiv
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_CompanionTheory_Rodier_PiCoinv_twKer_piTensor_le
import Theorems.hex_d1.hex_d7.Thm_GlobalTheory_CompanionTheory_Rodier_PiCoinv_pureSpan_le_twKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.PiCoinv
variable {α : Type} [Fintype α] {Γ X : α → Type} [∀ a, Group (Γ a)] [∀ a, AddCommGroup (X a)]
  [∀ a, Module ℂ (X a)]
namespace GlobalTheory.CompanionTheory.Rodier.PiCoinv
theorem _root_.solution (π : ∀ a, Representation ℂ (Γ a) (X a)) (H : ∀ a, Subgroup (Γ a))
    (χ : ∀ a, H a →* ℂˣ) :
    twKer (piTensor π) (piSub H) (piChar χ) = pureSpan fun a => twKer (π a) (H a) (χ a) := by
  exact le_antisymm (twKer_piTensor_le π H χ) (pureSpan_le_twKer π H χ)
end GlobalTheory.CompanionTheory.Rodier.PiCoinv
