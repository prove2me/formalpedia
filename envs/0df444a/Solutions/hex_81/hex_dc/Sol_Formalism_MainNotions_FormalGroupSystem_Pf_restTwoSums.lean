-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.restTwoSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:43:13.545444+00:00
-- url     : https://prove2.me/submissions/72beecff-432d-485d-8c26-8f23d21186d2

import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
import Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
import Theorems.hex_ed.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_frobenius_congruence_witt
import Theorems.hex_48.hex_41.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restTwoSums_of
import Theorems.hex_33.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_dual
import Theorems.hex_1e.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_frob_sum
import Theorems.hex_cf.hex_fa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_mu_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : TwoSumsCondition p :=
  restTwoSums_of (p := p)
    (fun K' _ _ vp hvp μ h0 h1 n => sx_mu_alt (p := p) (K' := K') vp hvp μ h0 h1 n)
    (fun n' B hev a b hab => sx_dual (p := p) B hev a b hab)
    (fun n' r0 r1 K' _ R s x hx => sx_frob_sum (p := p) R s x hx)
    (fun a => frobenius_congruence_witt (p := p) a)
end Formalism.MainNotions.FormalGroupSystem.Pf
