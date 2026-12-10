-- Prove2me | solution 1 for GlobalTheory.T.tameKilledCapelliSpace_finiteDimensional_of_finiteness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:48:12.359704+00:00
-- url     : https://prove2.me/submissions/245f4b36-22ae-4419-bfc5-9d749bae5f46

import Mathlib
import Definitions.hex_c9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKilledCapelliSpaceFiniteDimensionalOfFiniten
import Mathlib
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfCommutingFiniteAlgebraJointEi
import Definitions.hex_e7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenforms
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKilledCapelliSpaceFiniteDimensionalOfFinitenStatement
import Theorems.hex_e9.hex_da.Thm_GlobalTheory_CapKilled_finiteDimensional_space
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.AutGrowth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ), (∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E b) → ℂ), X.Finite → ∀ N : ℕ, FiniteDimensional ℂ (Submodule.span ℂ (GlobalTheory.HCF.formsGL E b L W X N))) → (∀ (τ : E →+* ℂ) (u : ℂ), ∃ w : Fin (b + 1) → ℂ, cap (a := b) τ u = ∑ j : Fin (b + 1), w j • cap (a := b) τ ((j : ℕ) : ℂ)) → ∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ), FiniteDimensional ℂ W → ∀ q : (E →+* ℂ) → ℂ → Polynomial ℂ, (∀ τ u, q τ u ≠ 0) → (∀ z ∈ Zalg E b, ∀ ψ ∈ GlobalTheory.CapKilled.space E b L W q, z ψ ∈ GlobalTheory.CapKilled.space E b L W q) → FiniteDimensional ℂ (GlobalTheory.CapKilled.space E b L W q) := by
  first | exact @GlobalTheory.CapKilled.finiteDimensional_space | exact GlobalTheory.CapKilled.finiteDimensional_space | (intros; apply GlobalTheory.CapKilled.finiteDimensional_space <;> assumption)
end _root_.GlobalTheory.T
