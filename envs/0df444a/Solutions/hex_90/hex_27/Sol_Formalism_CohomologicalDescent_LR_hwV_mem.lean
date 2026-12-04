-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.hwV_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:19:45.478526+00:00
-- url     : https://prove2.me/submissions/2eea53ba-b9a7-4f3d-9b81-cd23e81a67ca

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_a3.hex_aa.Thm_Formalism_CohomologicalDescent_LR_der_diag_iff
import Theorems.hex_0f.hex_37.Thm_Formalism_CohomologicalDescent_LR_hw_rowHom
import Theorems.hex_71.hex_72.Thm_Formalism_CohomologicalDescent_LR_der_hw_raise
import Theorems.hex_76.hex_67.Thm_Formalism_CohomologicalDescent_LR_der_hw_lower
import Theorems.hex_0b.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt_anti
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w) :
    hwV p q w lam2 ha hb ∈ W0 p q w lam2 := by
  have hanti := LD.ld_blockWt_anti p q w lam2 ha hb
  rw [mem_orthogonal_frame_iff]
  refine ⟨fun α a => Subtype.ext ?_, fun α β => Subtype.ext ?_⟩
  · rw [EV_coe]
    refine der_hw_raise _ _ _ ?_
    show (Fin.castAdd q α) < (Fin.natAdd p a)
    rw [Fin.lt_def]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    omega
  · rw [EV_coe]
    have hval : ∀ γ : Fin p, LD.blockWt p q w lam2 (Fin.castAdd q γ) = w := fun γ => Fin.append_left _ _ γ
    show der _ _ (Fin.castAdd q α) (Fin.castAdd q β) (hw ℚ le_rfl (LD.blockWt p q w lam2)) = _
    rcases lt_trichotomy α β with h | h | h
    · rw [if_neg (ne_of_lt h)]
      exact der_hw_raise _ _ _ (by rw [Fin.lt_def] at h ⊢; simpa using h)
    · subst h
      rw [if_pos rfl, (der_diag_iff _ _).1 (hw_rowHom _ hanti), hval]
      rfl
    · rw [if_neg (ne_of_gt h)]
      exact der_hw_lower _ hanti _ _ (by rw [Fin.lt_def] at h ⊢; simpa using h) (by rw [hval, hval])
end Formalism.CohomologicalDescent.LR
