-- Prove2me | solution 1 for GlobalTheory.T.exists_rep_agreeing_on_kernels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:12:27.975959+00:00
-- url     : https://prove2.me/submissions/2a081b15-2855-447a-8821-3699adfc17bf

import Mathlib
import Definitions.hex_64.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepPatchTwist
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_5f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepPatchTwistStatement
import Theorems.hex_5d.hex_dc.Thm_GlobalTheory_exists_rep_patch_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Γ k : Type) [Group Γ] [Field k] (n : ℕ) (ρ₀ ρ' : Γ →* GL (Fin n) k) (η₀ η : Γ →* ℤˣ) (P : GL (Fin n) k) (s : Γ), η₀ s = 1 → η s = -1 → (∀ g, η₀ g = 1 → η g = 1 → ρ' g = P⁻¹ * ρ₀ g * P) → (∀ Y : Matrix (Fin n) (Fin n) k, (∀ g, η₀ g = 1 → η g = 1 → ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * Y = Y * ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) → ((ρ₀ s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * Y = Y * ((ρ₀ s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) → ∃ ρ : Γ →* GL (Fin n) k, (∀ g, η₀ g = 1 → ρ g = ρ₀ g) ∧ ∀ g, η g = 1 → ρ g = P * ρ' g * P⁻¹ := by
  first | exact @GlobalTheory.exists_rep_patch_twist | exact GlobalTheory.exists_rep_patch_twist | (intros; apply GlobalTheory.exists_rep_patch_twist <;> assumption)
end _root_.GlobalTheory.T
