-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.levZ_rowDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:10.459615+00:00
-- url     : https://prove2.me/submissions/9ebfc04b-080a-4b81-86bc-5913ea7b9b49

import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
import Definitions.hex_30.hex_c3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrfcApplyWordAppendSingle
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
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
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (b b' : Fin q) (k : ℕ)
    (f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) (hf : f ∈ LevZ p q w lam2) :
    rowDiv ℚ (Fin.natAdd p b) (Fin.natAdd p b') k f ∈ LevZ p q w lam2 := by
  unfold LevZ at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ω, rfl⟩ := hx
    exact Submodule.subset_span ⟨(b, b', k) :: ω, rfl⟩
  | zero => simpa [rowDiv] using Submodule.zero_mem _
  | add x y _ _ hx hy => rw [rowDiv_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have e : rowDiv ℚ (Fin.natAdd p b) (Fin.natAdd p b') k (c • x) =
        c • rowDiv ℚ (Fin.natAdd p b) (Fin.natAdd p b') k x :=
      map_zsmul (rowDivL ℚ (n := p + q) (Fin.natAdd p b) (Fin.natAdd p b') k) c x
    rw [e]
    exact Submodule.smul_mem _ c hx
end Formalism.CohomologicalDescent.LR
