-- Prove2me | solution 1 for BN.matrix_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:30:08.874879+00:00
-- url     : https://prove2.me/submissions/5133fccc-3546-4968-8b5e-b378cd897d6b

import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Theorems.hex_3b.hex_94.Thm_BN_exists_supporting_minimizer
import Theorems.hex_f6.hex_c1.Thm_BN_isCompletelyPositive_M_gram_iff_nonzero
import Theorems.hex_b6.hex_a6.Thm_BN_isCompletelyPositive_M_of_closed_halfplane
import Theorems.hex_c7.hex_64.Thm_BN_isCompletelyPositive_M_of_nonneg_inners
import Theorems.hex_77.hex_b7.Thm_BN_isCompletelyPositive_M_of_tied_minimizers
import Theorems.hex_11.hex_54.Thm_BN_isCompletelyPositive_M_of_unique_minimizer


set_option autoImplicit true
open Matrix
open BN
noncomputable section
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (z : n → Fin 2 → ℝ) {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hwz : ∀ i, 0 ≤ w ⬝ᵥ z i) :
    IsCompletelyPositive (M (gram z)) := by
  rw [isCompletelyPositive_M_gram_iff_nonzero]
  set z' : {i // z i ≠ 0} → Fin 2 → ℝ := fun i => z i.1
  have hnz : ∀ i, z' i ≠ 0 := fun i => i.2
  have hwz' : ∀ i, 0 ≤ w ⬝ᵥ z' i := fun i => hwz i.1
  by_cases hnn : ∀ i j, 0 ≤ z' i ⬝ᵥ z' j
  · exact isCompletelyPositive_M_of_nonneg_inners z' hnn
  · push Not at hnn
    by_cases hopen : ∀ i, 0 < w ⬝ᵥ z' i
    · haveI : Nonempty {i // z i ≠ 0} := ⟨hnn.choose⟩
      obtain ⟨i0, hside⟩ := exists_supporting_minimizer z' hnz hw hopen
      by_cases huniq : ∀ i, det2 (normalize (z' i0)) (z' i) = 0 → i = i0
      · exact isCompletelyPositive_M_of_unique_minimizer z' hnz
          ⟨w, hw, hopen⟩ hnn i0 hside huniq
      · exact isCompletelyPositive_M_of_tied_minimizers z' hnz
          ⟨w, hw, hopen⟩ hnn i0 hside huniq
    · exact isCompletelyPositive_M_of_closed_halfplane z' hw hwz'
end BN
