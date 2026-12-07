-- Prove2me | solution 2 for Formalism.L2.Col.rll_mem_dLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:40:52.358416+00:00
-- url     : https://prove2.me/submissions/f523165c-8006-4451-a0e8-6bc48d303c85

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] (n : ℕ) [NeZero n]
theorem solution (c : E) (x : Fin n → E) :
    x ∈ rll_dLat n c ↔ (∀ i, i ≠ lastIdx n → x i ∈ intOE E) ∧ c * x (lastIdx n) ∈ intOE E := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
