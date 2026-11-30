-- Prove2me | solution 1 for GlobalTheory.T.linear_independent_complex_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:06:20.697074+00:00
-- url     : https://prove2.me/submissions/20f89fa9-a3b4-495a-ab46-47335a787584

import Mathlib
import Definitions.hex_82.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMap
import Mathlib
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Theorems.hex_6b.hex_74.Thm_GlobalTheory_linearIndependent_real_map_of_fieldEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] {r n : ℕ} (τ : E →+* ℂ) (e : Fin n → Matrix (Fin r) (Fin r) E), LinearIndependent E e → LinearIndependent ℝ (fun i => (e i).map τ) := by
  first | exact @GlobalTheory.linearIndependent_real_map_of_fieldEmb | exact GlobalTheory.linearIndependent_real_map_of_fieldEmb | (intros; apply GlobalTheory.linearIndependent_real_map_of_fieldEmb <;> assumption)
end _root_.GlobalTheory.T
