-- Prove2me | solution 1 for SparseBinaryExponentStreamedSwap.executable_streamed_swap
-- status  : ACCEPTED   (disprove)
-- author  : @hao jia
-- created : 2026-12-01T06:32:17.284177+00:00
-- url     : https://prove2.me/submissions/9cf527ff-0cff-4086-ba2a-6fbac3527cc0

import Definitions.hex_fd.hex_d7.Def_Def_SparseBinaryExponentStreamedSwap
import Lean.Elab.Tactic.Omega

namespace SparseBinaryExponentStreamedSwap

noncomputable section

/-- The two nonzero coefficient blocks use different middle coordinates. -/
def orthogonalInput (b : ℕ) (hb : 2 ≤ b) : Input 1 b 1 1 1 where
  expA := fun _ => 0
  expB := fun _ => 0
  coeffA := fun _ _ beta => if beta.val = 0 then 1 else 0
  coeffB := fun _ beta _ => if beta.val = 1 then 1 else 0
  expA_injective := by intro i j _; exact Subsingleton.elim i j
  expB_injective := by intro i j _; exact Subsingleton.elim i j
  coeffA_nonzero := by
    intro i
    exact ⟨0, ⟨0, by omega⟩, by simp⟩
  coeffB_nonzero := by
    intro i
    exact ⟨⟨1, by omega⟩, 0, by simp⟩

theorem orthogonalInput_compressedH (b : ℕ) (hb : 2 ≤ b)
    (row : Fin 1 × Fin 1) (col : Fin 1 × Fin 1) :
    compressedH (orthogonalInput b hb) row col = 0 := by
  apply Finset.sum_eq_zero
  intro beta _
  by_cases h : beta.val = 0
  · simp [orthogonalInput, h]
  · simp [orthogonalInput, h]

theorem orthogonalInput_rank_zero (b : ℕ) (hb : 2 ≤ b) (r : ℕ)
    (cert : FactorCertificate (r := r) (orthogonalInput b hb)) : r = 0 := by
  have hr := cert.minimal 0 ⟨
    (fun _ k => Fin.elim0 k),
    (fun k => Fin.elim0 k),
    (by intro row col; simp [orthogonalInput_compressedH])⟩
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem orthogonalInput_peak_lower_bound (b : ℕ) (hb : 2 ≤ b) :
    2 * b + 2 ≤ (runStream (orthogonalInput b hb)).peakFieldCells := by
  classical
  simp [runStream, emptyStreamState, stateCells, arrayCells]

end
end SparseBinaryExponentStreamedSwap

open SparseBinaryExponentStreamedSwap in
/-- Refutation of the original target, with both sparse supports nonempty. -/
theorem solution : ¬ ExecutableStreamedSwapTarget := by
  intro h
  obtain ⟨C, hC⟩ := h
  let b := C + 2
  have hb : 2 ≤ b := by dsimp [b]; omega
  let X := orthogonalInput b hb
  obtain ⟨r, cert, hrep, hproduct, hminimal, hwork, hspace⟩ := hC 1 b 1 1 1 X
  have hr : r = 0 := orthogonalInput_rank_zero b hb r cert
  subst r
  have hpeak : 2 * b + 2 ≤ (runStream X).peakFieldCells :=
    orthogonalInput_peak_lower_bound b hb
  simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero,
    Nat.zero_add, Nat.reduceAdd] at hspace
  dsimp [b] at hpeak
  omega

#print axioms solution
