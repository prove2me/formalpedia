-- Prove2me | solution 2 for GlobalTheory.T.exists_column_highest_weight_polynomial_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:23:13.794323+00:00
-- url     : https://prove2.me/submissions/b53bf8f8-85b9-47e9-9d14-88b010c1ccbc

import Mathlib
import Definitions.hex_4f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMap
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMapStatement
import Theorems.hex_ca.hex_60.Thm_GlobalTheory_DefLift_exists_colHighest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (m n : ℕ) (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] (U : Submodule ℂ (X →ₗ[ℂ] Pol ι m n)), U ≠ ⊥ → (∀ Φ ∈ U, ∀ τ g, colSub m τ g ∘ₗ Φ ∈ U) → ∃ Φ ∈ U, Φ ≠ 0 ∧ (∀ τ k l, k < l → colLie m τ k l ∘ₗ Φ = 0) ∧ ∃ μ : ι → Fin n → ℤ, ∀ τ k, colLie m τ k k ∘ₗ Φ = (μ τ k : ℂ) • Φ := by
  first | exact @GlobalTheory.DefLift.exists_colHighest | exact GlobalTheory.DefLift.exists_colHighest | (intros; apply GlobalTheory.DefLift.exists_colHighest <;> assumption)
end _root_.GlobalTheory.T
