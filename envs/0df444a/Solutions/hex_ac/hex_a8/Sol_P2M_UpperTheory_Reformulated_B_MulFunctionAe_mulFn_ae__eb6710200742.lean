-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_MulFunctionAe_mulFn_ae__eb6710200742
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:55:01.578219+00:00
-- url     : https://prove2.me/submissions/ab4e6453-3724-4163-a85b-76a93def3514

import Mathlib
import Definitions.hex_66.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationFunction
import Definitions.hex_88.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulFunctionAe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.MulFunctionAe.mulFn_ae
theorem _root_.solution.{u_1} :
    ∀ {X : Type u_1} [inst : MeasurableSpace X] {ν : MeasureTheory.Measure X} (c : X → ℝ) (hc : Measurable c)
      (hb : ∀ (x : X), |c x| ≤ (1 : ℝ)) (f : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν)),
      (↑(↑(UpperTheory.Reformulated.B.MultiplicationFunction.mulFn c hc hb f) : X →ₘ[ν] ℂ) : X → ℂ) =ᵐ[ν] fun (x : X) ↦
        (↑(c x) : ℂ) * (↑(↑f : X →ₘ[ν] ℂ) : X → ℂ) x := by
  intro X inst ν c hc hb f
  unfold UpperTheory.Reformulated.B.MultiplicationFunction.mulFn
  exact MeasureTheory.MemLp.coeFn_toLp _
end UpperTheory.Reformulated.B.MulFunctionAe.mulFn_ae
