-- Prove2me | solution 1 for GlobalTheory.DualWeyl.Repro.extremal_reproducing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:51:59.948679+00:00
-- url     : https://prove2.me/submissions/5274b39d-edbf-4753-9cae-91520f4789d4

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
import Theorems.hex_7c.hex_d4.Thm_GlobalTheory_DualWeyl_Repro_exists_repr
import Theorems.hex_70.hex_46.Thm_GlobalTheory_DualWeyl_Repro_normSq_repr
import Theorems.hex_43.hex_8c.Thm_GlobalTheory_DualWeyl_Repro_rowAct_diagonal_repr
import Theorems.hex_47.hex_70.Thm_GlobalTheory_DualWeyl_Repro_isWeightedHomogeneous_of_torus
import Theorems.hex_a6.hex_96.Thm_GlobalTheory_DualWeyl_eq_evalAt_one_smul_extremal_of_rowWeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField MeasureTheory
open scoped Matrix ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.DualWeyl GlobalTheory.DualWeyl.Repro
variable {N : ℕ} {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl.Repro
theorem _root_.solution : ∀ (N : ℕ) (la : Fin N → ℕ), Antitone la →
    (∀ f ∈ nabla la ℂ, form la f (extremal la ℂ) = evalAt 1 f) ∧ normSq la (extremal la ℂ) = 1 := by
  intro N la hla
  obtain ⟨k, hk⟩ := exists_repr la
  have h1 := normSq_repr hla hk
  have h2 : evalAt 1 k.1 = 1 := by rw [← hk, form_self, h1, Complex.ofReal_one]
  have h3 := GlobalTheory.DualWeyl.eq_evalAt_one_smul_extremal_of_rowWeight ℂ N la hla k.1 k.2 (isWeightedHomogeneous_of_torus (rowAct_diagonal_repr hk))
  rw [h2, one_smul] at h3
  rw [← h3]
  exact ⟨fun f hf => hk ⟨f, hf⟩, h1⟩
end GlobalTheory.DualWeyl.Repro
