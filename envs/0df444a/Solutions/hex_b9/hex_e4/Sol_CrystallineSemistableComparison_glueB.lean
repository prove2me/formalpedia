-- Prove2me | solution 1 for CrystallineSemistableComparison.glueB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:27:15.111626+00:00
-- url     : https://prove2.me/submissions/5eed123b-a7df-4192-8b29-9edc1670efe2

import Mathlib
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_9f.hex_be.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernCompatGlue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution : GlueB := fun l _ K Amp hMain hC h1 =>
  ⟨GlueB'.bmap Amp hMain hC h1, GlueB'.bphi Amp hMain hC h1, rfl⟩
end CrystallineSemistableComparison
