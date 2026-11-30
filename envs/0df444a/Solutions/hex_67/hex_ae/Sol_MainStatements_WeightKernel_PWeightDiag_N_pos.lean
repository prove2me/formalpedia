-- Prove2me | solution 1 for MainStatements.WeightKernel.PWeightDiag.N_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:58.649133+00:00
-- url     : https://prove2.me/submissions/3f851e8f-63ae-4c96-a67a-5c88614cf38b

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_29.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeightDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate Pointwise
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PWeightDiag
namespace MainStatements.WeightKernel.PWeightDiag
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ≠ 0) : 0 < N M := by
  obtain ⟨a, b, hab⟩ : ∃ a b, M a b ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hM (Matrix.ext hc)
  have h1 : 0 < Complex.normSq (M a b) := Complex.normSq_pos.mpr hab
  have h2 : Complex.normSq (M a b) ≤ ∑ b', Complex.normSq (M a b') :=
    Finset.single_le_sum (f := fun b' => Complex.normSq (M a b')) (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ b)
  have h3 : ∑ b', Complex.normSq (M a b') ≤ N M :=
    Finset.single_le_sum (f := fun a' => ∑ b', Complex.normSq (M a' b'))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (Finset.mem_univ a)
  linarith
end MainStatements.WeightKernel.PWeightDiag
