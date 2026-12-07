-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.integrable_fX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:32.987915+00:00
-- url     : https://prove2.me/submissions/d4959310-460a-46aa-9089-c228e12fc16b

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_a3.hex_b3.Thm_GlobalTheory_CompanionTheory_LCDer_continuous_fX
import Theorems.hex_61.hex_27.Thm_GlobalTheory_CompanionTheory_LCDer_fX_bound
import Theorems.hex_3a.hex_89.Thm_GlobalTheory_CompanionTheory_LCDer_integrable_bound
import Theorems.hex_59.hex_3a.Thm_GlobalTheory_CompanionTheory_LCDer_self_mem_nb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution (Q : Sw) {h : M22} {t : ℂ} (hh : (Matrix.of h).det ≠ 0) (ht : t ≠ 0) {M : complexMatrix3}
    (hM : (Matrix.of M).det ≠ 0) : Integrable (fX Q h t M) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ Y : E5, (1 + ‖Y‖) ^ 7 * ‖iteratedFDeriv ℝ 0 (⇑Q) Y‖ ≤ S :=
    ⟨_, fun Y => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (7, 0)) le_rfl le_rfl Q Y⟩
  exact (integrable_bound _).mono' (continuous_fX Q h t M).aestronglyMeasurable
    (ae_of_all _ fun p => fX_bound Q hh ht (self_mem_nb hM) hS p)
end GlobalTheory.CompanionTheory.LCDer
