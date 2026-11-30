-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.nlam_maps_Xa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:39:04.774718+00:00
-- url     : https://prove2.me/submissions/365ddd11-d2d1-46d2-ab71-d790d0cd7cf6

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
import Theorems.hex_ec.hex_28.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_Xa_zero
import Theorems.hex_0e.hex_34.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_Xflag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F)
    (a : ℕ) : ∀ x ∈ F.fl.Xa a, n x ∈ F.fl.Xa a := by
  cases a with
  | zero =>
    intro x hx
    rw [Xa_zero] at hx ⊢
    rw [(Submodule.mem_bot E).1 hx, map_zero]
    exact Submodule.zero_mem _
  | succ j => exact nlam_maps_Xflag hn j
end PI.TermAttrConst.UnitaryGroupMassFormula
