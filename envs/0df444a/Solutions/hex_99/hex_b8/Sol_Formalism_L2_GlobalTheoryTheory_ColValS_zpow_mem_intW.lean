-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.zpow_mem_intW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:32:18.842502+00:00
-- url     : https://prove2.me/submissions/b54b12f9-e151-433f-8f14-9c57fc617a56

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (u : (intW Pl w)ˣ) (z : ℤ) : ((u : intW Pl w) : LL) ^ z ∈ intW Pl w := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem (u : intW Pl w).2 m
  · have e : ((u : intW Pl w) : LL) * (((u⁻¹ : (intW Pl w)ˣ) : intW Pl w) : LL) = 1 := congrArg Subtype.val u.mul_inv
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← eq_inv_of_mul_eq_one_right e]
    exact pow_mem (u⁻¹ : (intW Pl w)ˣ).1.2 m
end Formalism.L2.GlobalTheoryTheory.ColValS
