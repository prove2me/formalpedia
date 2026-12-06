-- Prove2me | solution 2 for GlobalTheory.T.eventually_finiteAdelicUnitaryComponent_mem_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:30.827832+00:00
-- url     : https://prove2.me/submissions/6133f4a2-1083-44ea-83e6-85e3d79b2dbf

import Mathlib
import Definitions.hex_c5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteAdelicUnitaryComponentMemIntegra
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteAdelicUnitaryComponentMemIntegraStatement
import Theorems.hex_1c.hex_cb.Thm_GlobalTheory_BCT_LocAE_eventually_mem_KL
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, ∀ x : finU E n, ∀ᶠ w in cofinite, toSub (UL n w) (cLoc w (x : UA E n)) ∈ KL n w := by
  first | exact @GlobalTheory.BCT.LocAE.eventually_mem_KL | exact GlobalTheory.BCT.LocAE.eventually_mem_KL | (intros; apply GlobalTheory.BCT.LocAE.eventually_mem_KL <;> assumption)
end _root_.GlobalTheory.T
