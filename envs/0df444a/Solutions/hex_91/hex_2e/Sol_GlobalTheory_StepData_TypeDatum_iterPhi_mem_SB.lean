-- Prove2me | solution 1 for GlobalTheory.StepData.TypeDatum.iterPhi_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T22:14:38.435837+00:00
-- url     : https://prove2.me/submissions/6c84971b-c96c-4fc4-9f68-a5508a6a5ab8

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Theorems.hex_5c.hex_1f.Thm_GlobalTheory_StepData_TypeDatum_Phi_add
import Theorems.hex_01.hex_fd.Thm_GlobalTheory_StepData_TypeDatum_intM_of_Phi_ne_zero
import Theorems.hex_15.hex_84.Thm_GlobalTheory_StepData_mem_SB_of_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
variable {r : Type*} [Fintype r] [DecidableEq r]
namespace GlobalTheory.StepData
namespace TypeDatum
theorem _root_.solution (P : TypeDatum k r) (μ : ℕ → kˣ →* ℂˣ) (hμ : ∀ j, IsTame (μ j)) (j : ℕ) :
    P.iterPhi t μ hμ j ∈ SB (Matrix (Ix r t (j + 1)) (Ix r t j) k) :=
  mem_SB_of_periodic
    (fun x hx i l => by simpa using TypeDatum.intM_of_Phi_ne_zero _ _ hx ((ixSucc r t j).symm i) l)
    fun x y hy => TypeDatum.Phi_add _ (hμ _) (x.submatrix (ixSucc r t j) id) (y := y.submatrix (ixSucc r t j) id)
      fun _ _ => hy _ _
end TypeDatum
end GlobalTheory.StepData
