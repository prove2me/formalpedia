-- Prove2me | solution 1 for GlobalTheory.BCT.GoodInt.locPt_mem_KL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:12:21.999296+00:00
-- url     : https://prove2.me/submissions/11475d74-accc-4126-84fd-90c65496bd7a

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Theorems.hex_ed.hex_84.Thm_GlobalTheory_BCT_GoodInt_eventually_mem_KGL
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.GoodInt
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.BCT.GoodInt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, ∀ γ : UE E n,
    γ.1.val.charpoly.Separable → ∀ᶠ w in cofinite, locPt w γ ∈ KL n w := by
  intro E _ _ _ _ n γ _
  filter_upwards [eventually_mem_KGL (E := E) γ.1] with w hw
  unfold locPt toSub
  split_ifs with h
  · exact hw
  · exact one_mem _
end GlobalTheory.BCT.GoodInt
