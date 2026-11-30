-- Prove2me | solution 1 for GlobalTheory.T.rat_component_mem_ratPolysVanishingOnMatrixSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:25:45.45451+00:00
-- url     : https://prove2.me/submissions/6f8eed9f-12c1-4d33-b4e6-2fabd1e1f6f6

import Mathlib
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatComponentMemRatPolysVanishingOnMatrixSet
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatComponentMemRatPolysVanishingOnMatrixSetStatement
import Theorems.hex_47.hex_3d.Thm_GlobalTheory_ClassFin_component_mem_vanI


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ f : MvPolynomial (ι × ι) ℂ, (∀ g ∈ Γ, evC f g = 0) → ∀ (l : ℂ →ₗ[ℚ] ℚ) (f' : MvPolynomial (ι × ι) ℚ), (∀ m, MvPolynomial.coeff m f' = l (MvPolynomial.coeff m f)) → f' ∈ vanI Γ := by
  first | exact @GlobalTheory.ClassFin.component_mem_vanI | exact GlobalTheory.ClassFin.component_mem_vanI | (intros; apply GlobalTheory.ClassFin.component_mem_vanI <;> assumption)
end _root_.GlobalTheory.T
