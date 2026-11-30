-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.towerHyp_of_weightHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:25.055423+00:00
-- url     : https://prove2.me/submissions/0604566d-e00a-49b6-b3a2-2b21ffa272ec

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (T : ThetaX D) (h : Formalism.MainNotions.ZetaProductPairs.WtHyp T) : Hyp3 T (Formalism.MainNotions.ZetaProductPairs.parD T) := by
  obtain ⟨hI, hC, hG⟩ := h
  refine And.intro hI (And.intro ?_ (And.intro hC (And.intro ?_ (fun τ => rfl))))
  · intro τ
    exact ⟨(D.hcW D.u₀ τ).u_half, (D.hcW D.u₀ τ).v_int, (D.hcW D.u₀ τ).b_int, (D.hcW D.u₀ τ).e_int⟩
  · intro j hj τ x hx y hy hxy
    have h2 : ((D.R.rankY D.R.m : ℕ) : ℚ) ^ 3 < |x.1 - y.1| := by
      exact_mod_cast (hG j hj τ x hx y hy hxy).1
    exact h2
end Formalism.MainNotions.PDVS
