-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_GlueL__phi_smul_f89ab0cf91fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:53.485853+00:00
-- url     : https://prove2.me/submissions/5fe99c4d-4e7a-4e76-91a2-7132dcd08f24

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Theorems.hex_9a.hex_17.Thm_CrystallineSemistableComparison_GlueLim_hom_smul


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
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueL'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (Amp : ∀ M : Model l K, E.LineData M.X → Prop)
namespace CrystallineSemistableComparison.GlueL'
theorem _root_.solution {M : Model l K} (a : (dat Amp).Ch M) (j : ℕ) (c : (per l K).A) (y : ((dat Amp).A a).N j) :
    (dat Amp).phiA a j (c • y) = (per l K).φ c • (dat Amp).phiA a j y :=
  GlueLim.hom_smul (M.phiS j) c y
end CrystallineSemistableComparison.GlueL'
