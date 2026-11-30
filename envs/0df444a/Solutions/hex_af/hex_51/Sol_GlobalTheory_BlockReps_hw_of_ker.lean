-- Prove2me | solution 1 for GlobalTheory.BlockReps.hw_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:42.660196+00:00
-- url     : https://prove2.me/submissions/189b4546-a257-44fe-8a2b-67ec30a1bfc1

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_BlockReps_shift
import Theorems.hex_22.hex_70.Thm_GlobalTheory_BlockReps_pair_root
import Theorems.hex_37.hex_c1.Thm_GlobalTheory_BlockReps_casVal_lt
import Theorems.hex_9a.hex_f1.Thm_GlobalTheory_BlockReps_exists_max
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf
import Theorems.hex_66.hex_42.Thm_GlobalTheory_BlockReps_stable_ker
import Theorems.hex_1d.hex_d8.Thm_GlobalTheory_BlockReps_casVal_of_ker
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_BlockReps_hw_dominant
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
import Theorems.hex_53.hex_73.Thm_GlobalTheory_TensorHW_mem_wt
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
    {μ : Ix p q → ℚ} (hμ : ∀ a b, posC a b → ∃ k : ℕ, μ a - μ b = k) {x : V}
    (hx : x ∈ W ⊓ wtSub act μ) {n : ℕ}
    (hk : x ∈ LinearMap.ker ((casK act - ((casVal μ : ℚ) : ℂ) • 1) ^ n)) : x ∈ hwSub act μ := by
  refine mem_hw.2 ⟨mem_wt.1 hx.2, fun a b hab => ?_⟩
  by_contra hne
  set Y := W ⊓ LinearMap.ker ((casK act - ((casVal μ : ℚ) : ℂ) • 1) ^ n) with hY
  have hYs : KStable act Y := stable_inf hW (stable_ker hL _ _)
  haveI : FiniteDimensional ℂ Y := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨ν, h1, h2, h3⟩ := exists_max hL hYs ⊥ (fun ν => Below μ ν)
    (fun ν c d hcd h l hl => by
      rw [pair_root]; linarith [h l hl, hl c d hcd])
    ⟨μ + root a b, fun l hl => by rw [pair_root]; linarith [hl a b hab], fun hle =>
      hne (hle ⟨hYs _ (isKC_Eab (same_of_pos hab)) _ ⟨hx.1, hk⟩, shift hL (same_of_pos hab) hx.2⟩)⟩
  obtain ⟨w, hw, h0⟩ := SetLike.not_le_iff_exists.1 h2
  have hhw : IsHW act ν w := ⟨h0, mem_hw.2 ⟨mem_wt.1 hw.2, h3 w hw⟩⟩
  exact (casVal_lt (fun c d hcd => hw_dominant hL hYs hw.1 hhw hcd) hμ h1).ne'
    (casVal_of_ker hL hhw hw.1.2)
end GlobalTheory.BlockReps
