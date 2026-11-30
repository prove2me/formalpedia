-- Prove2me | solution 1 for GlobalTheory.IwahoriEigen.tailSum_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:07:31.201867+00:00
-- url     : https://prove2.me/submissions/6dbc60ac-fcde-43ab-82e0-2c9c3453bc9a

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Theorems.hex_68.hex_2a.Thm_GlobalTheory_IwahoriEigen_tailSum_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.IwahoriEigen
namespace GlobalTheory.IwahoriEigen
theorem _root_.solution {r : ℕ} {b : Fin r → ℕ} (hb : StrictAnti b) (i : Fin r) (j : ℕ) (hj : j ≤ r)
    (h0 : j ≠ i) (h1 : j ≠ i + 1) :
    tailSum b i + b i * i + 1 ≤ tailSum b j + b i * j := by
  have hi := i.2
  have A : ∀ d j : ℕ, j + d = i → tailSum b i + b i * i + d ≤ tailSum b j + b i * j := by
    intro d
    induction d with
    | zero => intro j h; simp [← h]
    | succ d ih =>
      intro j h
      have h2 := ih (j + 1) (by omega)
      have h3 := tailSum_succ b ⟨j, by omega⟩
      have h4 : b i < b ⟨j, by omega⟩ := hb (by rw [Fin.lt_def]; simp only; omega)
      simp only at h3
      rw [mul_add, mul_one] at h2
      omega
  have B : ∀ d : ℕ, i + 1 + d ≤ r →
      tailSum b i + b i * i + d ≤ tailSum b (i + 1 + d) + b i * (i + 1 + d) := by
    intro d
    induction d with
    | zero => intro _; rw [tailSum_succ b i]; simp only [add_zero]; nlinarith
    | succ d ih =>
      intro h
      have h2 := ih (by omega)
      have h3 := tailSum_succ b ⟨i + 1 + d, by omega⟩
      have h4 : b ⟨i + 1 + d, by omega⟩ < b i := hb (by rw [Fin.lt_def]; simp only; omega)
      simp only at h3
      rw [← add_assoc (i + 1 : ℕ) d 1, mul_add _ _ 1, mul_one]
      omega
  rcases lt_or_gt_of_ne h0 with h | h
  · have := A (i - j) j (by omega)
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have := B d hj
    omega
end GlobalTheory.IwahoriEigen
