-- Prove2me | solution 1 for Formalism.L2.S.Pv.ClassCounting.ddS_pow_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:48:01.928919+00:00
-- url     : https://prove2.me/submissions/35820a89-6609-4f91-9ab9-cf2ba094dfd5

import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_41.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdSPowLeOne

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
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ClassCounting
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW PI.TermsAtPtFiniteW.FrameW Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.ClassCounting
theorem _root_.solution (D : D7) (n : ℕ) : ddS D ^ n ≤ 1 := by
  unfold ddS
  rw [← FractionalIdeal.coeIdeal_pow]
  exact FractionalIdeal.coeIdeal_le_one
end Formalism.L2.S.Pv.ClassCounting
