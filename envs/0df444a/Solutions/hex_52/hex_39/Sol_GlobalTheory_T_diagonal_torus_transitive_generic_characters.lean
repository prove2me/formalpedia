-- Prove2me | solution 1 for GlobalTheory.T.diagonal_torus_transitive_generic_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:54.511934+00:00
-- url     : https://prove2.me/submissions/5add26dd-3d53-417d-92c6-815997843f07

import Mathlib
import Definitions.hex_83.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiagonalTorusTransitiveGenericCharacters
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_c0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiagonalTorusTransitiveGenericCharactersStatement
import Theorems.hex_c3.hex_63.Thm_GlobalTheory_St_G_Torus_torus_transitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [Finite k] (n t : ℕ) (ψ ψ' : AddChar k ℂ) (χ χ' : ℕ → MulChar k ℂ), ψ ≠ 1 → ψ' ≠ 1 → ∃ d : Fin n → kˣ, ∀ M : Matrix (Fin n) (Fin n) k, (InJ n t n false M ↔ InJ n t n false (diagonal (fun i => ((d i)⁻¹ : kˣ).1) * M * diagonal (fun i => (d i).1))) ∧ lamJ ψ' χ' n t 0 n M = (lamJ ψ χ n t 0 n (diagonal (fun i => ((d i)⁻¹ : kˣ).1) * M * diagonal (fun i => (d i).1)))⁻¹ := by
  first | exact @GlobalTheory.St.G.Torus.torus_transitive | exact GlobalTheory.St.G.Torus.torus_transitive | (intros; apply GlobalTheory.St.G.Torus.torus_transitive <;> assumption)
end _root_.GlobalTheory.T
