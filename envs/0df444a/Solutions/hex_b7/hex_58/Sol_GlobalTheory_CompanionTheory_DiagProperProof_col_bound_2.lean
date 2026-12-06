-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DiagProperProof.col_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:16.220348+00:00
-- url     : https://prove2.me/submissions/7a7cf8ce-a03f-437b-ba07-bb28402f4c27

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
import Theorems.hex_9d.hex_35.Thm_GlobalTheory_CompanionTheory_DiagProperProof_tr_eq
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiagProperProof
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ) _
namespace GlobalTheory.CompanionTheory.DiagProperProof
theorem _root_.solution {d : GL (Fin n) ℂ} {z : Fin n → ℂ} (hd : d.val = diagonal z) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective fun i => z i ^ 2) (p : GL (Fin n) ℂ) {B : ℝ}
    (hB : ∑ i, ‖tr z i (p * d * θ p⁻¹)‖ ≤ B) (k i : Fin n) : ‖p.val k i‖ ≤ B + 1 := by
  have h1 : ‖tr z i (p * d * θ p⁻¹)‖ ≤ B :=
    (Finset.single_le_sum (f := fun i => ‖tr z i (p * d * θ p⁻¹)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans hB
  rw [tr_eq hd hz hinj, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun _ _ => by positivity)] at h1
  have h2 : ‖p.val k i‖ ^ 2 ≤ ∑ k, ‖p.val k i‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖p.val k i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k)
  have h3 : 0 ≤ B := (by positivity : 0 ≤ ‖p.val k i‖ ^ 2).trans (h2.trans h1)
  nlinarith [sq_nonneg (‖p.val k i‖ - 1)]
end GlobalTheory.CompanionTheory.DiagProperProof
