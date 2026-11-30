-- Prove2me | solution 1 for BN.det_MX_snoc_y_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:43:33.72427+00:00
-- url     : https://prove2.me/submissions/24bd5fca-e6bc-4815-95fb-4be6ff9a9d3d

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_6c.hex_06.Thm_BN_det_add_diagonal_eq_sum_subset
import Theorems.hex_22.hex_2b.Thm_BN_elimIDiag_eq_zero_of_not_mem
import Theorems.hex_88.hex_c9.Thm_BN_MX_snoc_y_eq_gram_add_diag
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (e : Fin m → Fin k) (he : e.Injective) {jidx : Fin k} {ℓ : Fin p}
    (hj : jidx ∉ Set.range e) :
    ((M (Xconfig s t ρ x)).submatrix
        (elimRowY e ℓ) (idxZ (p := p) ∘ elimSnoc e jidx)).det =
      ∑ S ∈ (elimI m).powerset,
        (∏ i ∈ S, elimIDiag s (configD t ρ x) e i) *
          ((elimGramZY s t (ρ ℓ) (x ℓ) e jidx).submatrix
            (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ)
            (Subtype.val)).det := by
  rw [MX_snoc_y_eq_gram_add_diag s t ρ x hs ht hρ e he hj,
    det_add_diagonal_eq_sum_subset _ _ (elimI m)]
  intro a ha
  exact elimIDiag_eq_zero_of_not_mem s (configD t ρ x) e ha
end BN
