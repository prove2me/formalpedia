-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.expansions_multiply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:17.914253+00:00
-- url     : https://prove2.me/submissions/7bf97af4-1e9b-42f2-97d1-99fdb534923d

import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
import Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
import Theorems.hex_16.hex_7e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restGcA
import Theorems.hex_7c.hex_c7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_expansion_all_places_of_computation
import Theorems.hex_4e.hex_98.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restBeta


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
variable {p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (X : Sys p) (Y : Pend X) (hA : admitted D X Y) : ExpansionsMultiply D X Y :=
  expansion_all_places_of_computation D X Y hA (restBeta p) (restGcA X)
end Formalism.MainNotions.FormalGroupSystem.Pf
