-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.step_ccBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:03:54.646186+00:00
-- url     : https://prove2.me/submissions/8d9fff95-9aeb-4412-b1dc-34eab20e1b7f

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_b7.hex_7f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductor
import Theorems.hex_f5.hex_48.Thm_UpperTheory_TNZ_Grp_CharacterConductor_step_ccBasic_of_cond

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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace UpperTheory.TNZ.Grp
theorem _root_.solution : CompactConductorBasicProp (k := k) :=
  CharacterConductor.step_ccBasic_of_cond
end UpperTheory.TNZ.Grp
