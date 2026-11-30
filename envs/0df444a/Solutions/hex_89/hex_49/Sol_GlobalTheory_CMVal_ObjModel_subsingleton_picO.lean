-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.subsingleton_picO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:25:53.909801+00:00
-- url     : https://prove2.me/submissions/83bacc43-bf2a-4a87-acb8-70716fc5fedf

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_15.hex_9d.Thm_GlobalTheory_CMVal_ObjModel_exists_princ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution [IsPrincipalIdealRing (𝓞 E)] : Subsingleton (PicO (⊤ : Ideal (OF E))) := by
  refine QuotientGroup.subsingleton_iff.2 (eq_top_iff.2 fun y _ => ?_)
  obtain ⟨a, u, hu, rfl⟩ := exists_princ y
  rw [mul_one]
  exact Subgroup.mul_mem_sup ⟨a, rfl⟩ hu
end GlobalTheory.CMVal.ObjModel
