-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.expansion_all_places_of_computation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:26.427003+00:00
-- url     : https://prove2.me/submissions/35f07f2b-acc8-48f0-a05a-db62a90510f1

import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Theorems.hex_a4.hex_ab.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restSExpA_of
import Theorems.hex_ee.hex_c3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_all_places_of_restrictions
import Theorems.hex_54.hex_16.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restSIntA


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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (X : Sys p) (Y : Pend X) (hA : admitted D X Y) (hB : RestBeta p) (hG : RestGcA X) :
    ExpansionsMultiply D X Y :=
  all_places_of_restrictions (hA := hA) (hE := restSExpA_of X hB hG) (hI := restSIntA (X := X))
end Formalism.MainNotions.FormalGroupSystem.Pf
