-- Prove2me | solution 1 for GlobalTheory.T.mem_span_smul_of_smul_eq_zero_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:29:01.314806+00:00
-- url     : https://prove2.me/submissions/a0ba5c80-8b5b-47bc-ad1e-09ca3878984f

import Mathlib
import Definitions.hex_6a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFree
import Mathlib
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFreeStatement
import Theorems.hex_a5.hex_76.Thm_GlobalTheory_ker_smul_le_ideal_smul_of_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Λ : Type) [CommRing Λ] (t : Λ), (∀ x : Λ, t * x = 0 → x ∈ Ideal.span {t}) → ∀ (M : Type 1) [AddCommGroup M] [Module Λ M], Module.Free Λ M → ∀ m : M, t • m = 0 → m ∈ Ideal.span {t} • (⊤ : Submodule Λ M) := by
  first | exact @GlobalTheory.ker_smul_le_ideal_smul_of_free | exact GlobalTheory.ker_smul_le_ideal_smul_of_free | (intros; apply GlobalTheory.ker_smul_le_ideal_smul_of_free <;> assumption)
end _root_.GlobalTheory.T
