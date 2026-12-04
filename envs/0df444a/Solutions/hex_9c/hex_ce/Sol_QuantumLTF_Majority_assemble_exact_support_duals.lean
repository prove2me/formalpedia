-- Prove2me | solution 1 for QuantumLTF.Majority.assemble_exact_support_duals
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:24:49.713452+00:00
-- url     : https://prove2.me/submissions/182c176f-ab7e-45cb-b22f-db5b1353496f

import Mathlib
import Definitions.hex_9a.hex_84.Def_QuantumLTF_Majority_AdversaryModel
import Theorems.hex_46.hex_fb.Thm_QuantumLTF_Majority_lemma_4_5
namespace QuantumLTF.Majority

open QAlgorithms

theorem _root_.solution : ∀ C₀ : ℝ, 0 < C₀ → (∀ n k r : ℕ, 2 ≤ k → k ≤ n → 1 ≤ r → r ≤ k → ∃ X : Qubits n → Matrix (ExactSupports n r) (ExactSupports n r) ℝ, DualFeasible (fun A : ExactSupports n r => A.1) X ∧ DualCostAtMost X (C₀ * Real.log k)) → ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 2 ≤ k → k ≤ n → ∃ X : Qubits n → Matrix (BoundedSupports n k) (BoundedSupports n k) ℝ, DualFeasible (fun A : BoundedSupports n k => A.1) X ∧ DualCostAtMost X (C * Real.log k) := by
  first
  | exact (fun C₀ => (fun hh1 => (fun hh2 => QuantumLTF.Majority.lemma_4_5)))
  | (intros; exact (fun C₀ => (fun hh1 => (fun hh2 => QuantumLTF.Majority.lemma_4_5))))
  | (apply QuantumLTF.Majority.lemma_4_5 <;> first | assumption | infer_instance)

end QuantumLTF.Majority
