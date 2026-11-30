-- Prove2me | solution 1 for GlobalTheory.MixedDiscriminant.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:47.878347+00:00
-- url     : https://prove2.me/submissions/0c3615f0-9213-45b5-ae00-ec097bb5837a

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Theorems.hex_c8.hex_e0.Thm_GlobalTheory_HermFrame_gnorm_sq
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}
namespace GlobalTheory.MixedDiscriminant
theorem _root_.solution {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, ‖P.det‖ = 1 ∧
      ∏ i, gnorm G (fun a => P a i) ^ 2 = G.det.re := by
  have hT := hG.transpose
  refine ⟨hT.isHermitian.eigenvectorUnitary, ?_, ?_⟩
  · exact CStarRing.norm_of_mem_unitary (det_of_mem_unitary hT.isHermitian.eigenvectorUnitary.2)
  · rw [← det_transpose G, hT.isHermitian.det_eq_prod_eigenvalues]
    have : ∀ i, gnorm G (fun a => (hT.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) a i) ^ 2 =
        hT.isHermitian.eigenvalues i := by
      intro i
      rw [gnorm_sq hG, form_eq_transpose, hT.isHermitian.eigenvalues_eq]
      rfl
    simp only [this]
    change _ = (∏ i, ((hT.isHermitian.eigenvalues i : ℝ) : ℂ)).re
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
end GlobalTheory.MixedDiscriminant
