-- Prove2me | solution 1 for GlobalTheory.BlockReps.exists_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:21.736268+00:00
-- url     : https://prove2.me/submissions/08f61155-93ec-4851-8ee2-024d8742b5ba

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_aa.hex_57.Thm_GlobalTheory_BlockReps_finite_wts
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_BlockReps_shift
import Theorems.hex_22.hex_70.Thm_GlobalTheory_BlockReps_pair_root
import Theorems.hex_f2.hex_24.Thm_GlobalTheory_BlockReps_rho_lt
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_TensorHW_same_of_pos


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
theorem _root_.solution (hL : IsKLieAct act) {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hW : KStable act W)
    (S : Submodule ℂ V) (P : (Ix p q → ℚ) → Prop)
    (hP : ∀ μ a b, posC a b → P μ → P (μ + root a b))
    (h : ∃ μ, P μ ∧ ¬ W ⊓ wtSub act μ ≤ S) :
    ∃ μ, P μ ∧ ¬ W ⊓ wtSub act μ ≤ S ∧
      ∀ x ∈ W ⊓ wtSub act μ, ∀ a b, posC a b → act (Eab a b) x ∈ S := by
  have hf : {μ | P μ ∧ ¬ W ⊓ wtSub act μ ≤ S}.Finite :=
    (finite_wts (act := act) W).subset fun μ hμ h0 => hμ.2 (h0 ▸ bot_le)
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image _ (pair (rho p q)) hf h
  refine ⟨μ, hμ.1, hμ.2, fun x hx a b hab => ?_⟩
  by_contra hn
  have := hmax (μ + root a b) ⟨hP μ a b hab hμ.1, fun hle =>
    hn (hle ⟨hW _ (isKC_Eab (same_of_pos hab)) _ hx.1, shift hL (same_of_pos hab) hx.2⟩)⟩
  rw [pair_root] at this
  linarith [rho_lt hab]
end GlobalTheory.BlockReps
