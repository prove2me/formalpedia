-- Prove2me | solution 1 for GlobalTheory.BlockReps.finite_module_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:41.510126+00:00
-- url     : https://prove2.me/submissions/e900b8b0-e412-40ae-958c-68b9dc801c5f

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_BlockReps_hw_dominant
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_BlockReps_le_of_hw
import Theorems.hex_c6.hex_e5.Thm_GlobalTheory_BlockReps_exists_hw
import Theorems.hex_d8.hex_62.Thm_GlobalTheory_BlockReps_gen_irred
import Theorems.hex_32.hex_7a.Thm_GlobalTheory_BlockReps_ofType_hw
import Theorems.hex_94.hex_0b.Thm_GlobalTheory_BlockReps_exists_compl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution : ∀ (p q : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V), IsKLieAct act → ∀ W : Submodule ℂ V, FiniteDimensional ℂ W → KStable act W → (∀ v ∈ W, v ∈ ⨆ μ : Ix p q → ℚ, wtSub act μ) → (∀ U : Submodule ℂ V, U ≤ W → KStable act U → ∃ U' : Submodule ℂ V, KStable act U' ∧ U ⊓ U' = ⊥ ∧ U ⊔ U' = W) ∧ (W ≠ ⊥ → ∃ μ v, v ∈ W ∧ IsHW act μ v) ∧ (∀ v ∈ W, v ∈ ⨆ μ : Ix p q → ℚ, Submodule.span ℂ {w | w ∈ W ∧ OfType act μ w}) ∧ (∀ μ v, v ∈ W → IsHW act μ v → (∀ a b, posC a b → ∃ k : ℕ, μ a - μ b = k) ∧ OfType act μ v ∧ ∀ U : Submodule ℂ V, KStable act U → U ≤ sInf {N | v ∈ N ∧ KStable act N} → U = ⊥ ∨ v ∈ U) := by
  intro p q V _ _ act hL W _ hW hd
  refine ⟨exists_compl hL hW hd, exists_hw hL hW hd, ?_, fun μ v hvW hv =>
    ⟨fun a b hab => hw_dominant hL hW hvW hv hab, ofType_hw hL hW hvW hv, gen_irred hL hW hd hvW hv⟩⟩
  refine le_of_hw hL hW hd (fun Z hZ => ?_) fun μ v hvW hv =>
    Submodule.mem_iSup_of_mem μ (Submodule.subset_span ⟨hvW, ofType_hw hL hW hvW hv⟩)
  refine (iSup_le fun μ => Submodule.span_le.2 ?_ :
    (⨆ μ : Ix p q → ℚ, Submodule.span ℂ {w | w ∈ W ∧ OfType act μ w}) ≤
      (⨆ μ : Ix p q → ℚ, Submodule.span ℂ {w | w ∈ W ∧ OfType act μ w}).comap (act Z))
  rintro w ⟨hwW, M, h1, h2, h3, h4⟩
  exact Submodule.mem_iSup_of_mem μ (Submodule.subset_span ⟨hW Z hZ w hwW, M, h1, h3 Z hZ w h2, h3, h4⟩)
end GlobalTheory.BlockReps
