-- Prove2me | solution 1 for GlobalTheory.KFixIrr.degLE_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:25:20.876326+00:00
-- url     : https://prove2.me/submissions/d9034600-9d00-48d9-ae7a-60122e3e1dc3

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.KFixIrr
variable (ι : Type) [Fintype ι] (P Q R S : ℕ)
variable {ι P Q R S}
namespace GlobalTheory.KFixIrr
theorem _root_.solution : Monotone (degLE ι P Q R S) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨f, hf, e⟩ => ⟨f, hf.trans h, e⟩
end GlobalTheory.KFixIrr
