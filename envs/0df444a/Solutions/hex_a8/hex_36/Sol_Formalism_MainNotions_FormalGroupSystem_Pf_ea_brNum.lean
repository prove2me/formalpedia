-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_brNum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:40:42.228234+00:00
-- url     : https://prove2.me/submissions/815800f2-007b-42e6-945c-5d575bc2f8ee

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
import Theorems.hex_f6.hex_1b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gain_of_capacity_loss
import Theorems.hex_55.hex_be.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_gainG
import Theorems.hex_6a.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_sumEven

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
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {p : ℕ} [Fact p.Prime] (X : Sys p) : ea_BrNum X := by
  intro v j hj
  exact ⟨gain_of_capacity_loss (ea_hn X v) (X.std v) (J := j + 1) (by omega) hj,
    ea_gainG (ea_hn X v) (X.std v) (J := j + 1) (by omega) hj,
    ea_sumEven (ea_hn X v) (X.std v) (J := j + 1) (by omega) hj⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
