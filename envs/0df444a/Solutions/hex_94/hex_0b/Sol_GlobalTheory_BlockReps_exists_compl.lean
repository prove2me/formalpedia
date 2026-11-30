-- Prove2me | solution 1 for GlobalTheory.BlockReps.exists_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:24:38.017554+00:00
-- url     : https://prove2.me/submissions/a57d8e8e-ce16-4f6c-b1cd-3bfc10ac1726

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_03.hex_c8.Thm_GlobalTheory_BlockReps_stable_bot
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf
import Theorems.hex_29.hex_b6.Thm_GlobalTheory_BlockReps_stable_sup
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_BlockReps_le_of_hw
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_BlockReps_mem_gen
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_BlockReps_stable_gen
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_d8.hex_62.Thm_GlobalTheory_BlockReps_gen_irred
import Theorems.hex_ff.hex_5c.Thm_GlobalTheory_BlockReps_exists_max_image_of_bddAbove_finrank
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
    (hd : ∀ v ∈ W, v ∈ ⨆ μ, wtSub act μ) (U : Submodule ℂ V) (hUW : U ≤ W) (hU : KStable act U) :
    ∃ U' : Submodule ℂ V, KStable act U' ∧ U ⊓ U' = ⊥ ∧ U ⊔ U' = W := by
  obtain ⟨U', ⟨h1, h2, h3⟩, hmax⟩ := exists_max_image_of_bddAbove_finrank W
    (fun U' => KStable act U' ∧ Disjoint U U') ⟨stable_bot, disjoint_bot_right⟩
  refine ⟨U', h2, h3.eq_bot, le_antisymm (sup_le hUW h1)
    (le_of_hw hL hW hd (stable_sup hU h2) fun μ v hvW hv => ?_)⟩
  rcases gen_irred hL hW hd hvW hv ((U ⊔ U') ⊓ gen act v)
    (stable_inf (stable_sup hU h2) (stable_gen v)) inf_le_right with h | h
  · have := hmax (U' ⊔ gen act v) (sup_le h1 (gen_le hvW hW)) le_sup_left
      ⟨stable_sup h2 (stable_gen v), h3.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.2 h)⟩
    exact Submodule.mem_sup_right (this (Submodule.mem_sup_right (mem_gen v)))
  · exact h.1
end GlobalTheory.BlockReps
