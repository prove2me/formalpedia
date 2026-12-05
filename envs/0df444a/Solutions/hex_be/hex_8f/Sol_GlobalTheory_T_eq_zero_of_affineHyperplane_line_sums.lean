-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_affineHyperplane_line_sums
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:11:52.282029+00:00
-- url     : https://prove2.me/submissions/aa4ab64b-9d54-47a9-8e14-50099b89a45a

import Mathlib
import Definitions.hex_43.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSums
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSumsStatement
import Theorems.hex_3a.hex_6f.Thm_GlobalTheory_FiniteRadon_eq_zero_of_hyperplane_sums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (k W M : Type) [Field k] [Fintype k] [DecidableEq k] [AddCommGroup W] [Module k W] [Finite W] [AddCommGroup M] [Module ℂ M] (ψ : W → M), ψ 0 = 0 → (∀ g : Module.Dual k W, g ≠ 0 → ∑ᶠ x ∈ {x | g x = 1}, ψ x = 0) → (∀ x, ∑ a : kˣ, ψ ((a : k) • x) = 0) → ∀ x, ψ x = 0 := by
  first | exact @GlobalTheory.FiniteRadon.eq_zero_of_hyperplane_sums | exact GlobalTheory.FiniteRadon.eq_zero_of_hyperplane_sums | (intros; apply GlobalTheory.FiniteRadon.eq_zero_of_hyperplane_sums <;> assumption)
