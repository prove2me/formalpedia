-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Mid.phiP_cris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:03:36.975128+00:00
-- url     : https://prove2.me/submissions/99fb3ddb-865b-48b5-b151-e45cce7ec155

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Theorems.hex_33.hex_80.Thm_CrystallineSemistableComparison_Pb_Mid_phiA_succ
import Theorems.hex_c7.hex_1d.Thm_CrystallineSemistableComparison_PAlg_phi_cris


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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.Pb.Mid
variable (r : Res l K)
variable {r} {N : ℕ} (F : B.Fn (OK l K))
namespace CrystallineSemistableComparison.Pb.Mid
theorem _root_.solution (n N : ℕ) (a : Acris l) : phiP l n N ((base l).cris n a) = (base l).cris n (phiA l N a) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [phiP_succ, ih, phiA_succ, (base l).phi_cris]
end CrystallineSemistableComparison.Pb.Mid
