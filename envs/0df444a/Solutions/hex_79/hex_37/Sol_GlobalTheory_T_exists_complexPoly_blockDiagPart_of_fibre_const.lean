-- Prove2me | solution 1 for GlobalTheory.T.exists_complexPoly_blockDiagPart_of_fibre_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:45:14.914805+00:00
-- url     : https://prove2.me/submissions/9b4f1c5c-7154-474e-b781-f3498e30cc6c

import Mathlib
import Definitions.hex_39.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsComplexPolyBlockDiagPartOfFibreConst
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_59.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsComplexPolyBlockDiagPartOfFibreConstStatement
import Theorems.hex_1f.hex_fc.Thm_GlobalTheory_ClassFin_exists_evC_blk_of_fibre_const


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ), IsQGroup Γ → e * e = e → (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) → ∀ f : MvPolynomial (ι × ι) ℂ, (∀ x ∈ Γ, ∀ x' ∈ Γ, blk e x = blk e x' → evC f x = evC f x') → ∃ b : MvPolynomial (ι × ι) ℂ, ∀ x ∈ Γ, evC f x = evC b (blk e x) := by
  first | exact @GlobalTheory.ClassFin.exists_evC_blk_of_fibre_const | exact GlobalTheory.ClassFin.exists_evC_blk_of_fibre_const | (intros; apply GlobalTheory.ClassFin.exists_evC_blk_of_fibre_const <;> assumption)
end _root_.GlobalTheory.T
