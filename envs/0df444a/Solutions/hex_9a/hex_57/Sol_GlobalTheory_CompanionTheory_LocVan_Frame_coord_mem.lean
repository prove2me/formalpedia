-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.Frame.coord_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:59:09.22414+00:00
-- url     : https://prove2.me/submissions/9bb37066-8ab4-47c8-954f-4dc88065561f

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
import Theorems.hex_31.hex_ff.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_aeval_eig
import Theorems.hex_1a.hex_b1.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_aeval_stable
import Theorems.hex_67.hex_24.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_mulVec_sum_smul
import Theorems.hex_38.hex_71.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_expand
import Theorems.hex_a7.hex_24.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_eig_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan.Frame
theorem _root_.solution (A : Matrix (Fin n) (Fin n) ℂ) (P : GL (Fin n) ℂ) (l : Fin n → ℂ)
    (hl : Function.Injective l) (hA : A * P.val = P.val * Matrix.diagonal l)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ x ∈ W, A *ᵥ x ∈ W) {x : Fin n → ℂ} (hx : x ∈ W)
    (i : Fin n) (hi : ((P⁻¹ : GL (Fin n) ℂ).val *ᵥ x) i ≠ 0) : P.val *ᵥ Pi.single i 1 ∈ W := by
  classical
  have e1 : (Polynomial.aeval A (Lagrange.basis Finset.univ l i)) *ᵥ x =
      ((P⁻¹ : GL (Fin n) ℂ).val *ᵥ x) i • (P.val *ᵥ Pi.single i 1) := by
    conv_lhs => rw [expand P x, mulVec_sum_smul]
    rw [Finset.sum_eq_single i]
    · rw [aeval_eig A _ _ (eig_col A P l hA i),
        Lagrange.eval_basis_self hl.injOn (Finset.mem_univ i), one_smul]
    · intro j _ hj
      rw [aeval_eig A _ _ (eig_col A P l hA j),
        Lagrange.eval_basis_of_ne hj.symm (Finset.mem_univ j), zero_smul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 := aeval_stable A W hW (Lagrange.basis Finset.univ l i) x hx
  rw [e1] at h2
  exact (W.smul_mem_iff hi).1 h2
end GlobalTheory.CompanionTheory.LocVan.Frame
