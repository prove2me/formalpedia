-- Prove2me | solution 1 for GlobalTheory.T.hilbert_finiteness_leftInvariantMatrixPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:32:06.145796+00:00
-- url     : https://prove2.me/submissions/bd7dae2c-b223-4bc6-afdf-7103e0b32ba7

import Mathlib
import Definitions.hex_fa.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPoly
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_a6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPolyStatement
import Theorems.hex_ba.hex_70.Thm_GlobalTheory_ClassFin_HilbertFin_hilbert_finiteness


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (Rey : MvPolynomial (ι × ι) ℂ →ₗ[ℂ] MvPolynomial (ι × ι) ℂ), IsReynolds Γ Rey → ∃ s : Finset (MvPolynomial (ι × ι) ℂ), (∀ F ∈ s, IsInv Γ F ∧ ∃ n, F.IsHomogeneous n) ∧ ∀ f, IsInv Γ f → f ∈ Algebra.adjoin ℂ (s : Set (MvPolynomial (ι × ι) ℂ)) := by
  first | exact @GlobalTheory.ClassFin.HilbertFin.hilbert_finiteness | exact GlobalTheory.ClassFin.HilbertFin.hilbert_finiteness | (intros; apply GlobalTheory.ClassFin.HilbertFin.hilbert_finiteness <;> assumption)
end _root_.GlobalTheory.T
