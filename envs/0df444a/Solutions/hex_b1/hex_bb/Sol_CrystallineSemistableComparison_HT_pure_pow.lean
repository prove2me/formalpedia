-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.pure_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:41:17.738494+00:00
-- url     : https://prove2.me/submissions/0d9d16b0-0f76-40d2-aeb4-b8a55ea81f20

import Mathlib
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_c1.hex_11.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SumCoord
import Theorems.hex_ce.hex_a3.Thm_CrystallineSemistableComparison_HT_pure_cup
import Theorems.hex_ce.hex_ea.Thm_CrystallineSemistableComparison_HT_dual_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (P : HTPre l K) (E : EtSide (Model.Sm (l := l) (K := K))) (hF : KForm) {M : Model l K} (hM : M.Sm)
    (o : M.T 0) (ho : ∀ k, o.lev k = GlobalTheory.EtC.one (l ^ k) M.spc) {v : M.T 2} {c : Hdg M.q 1 2} (hv : Pure P M 1 2 v c) :
    ∀ k : ℕ, ∃ w : M.T (2 * k), Pure P M k (2 * k) w (powH M.q c k)
  | 0 => ⟨o, P.one M hM o ho, fun a ha φ => by
      rw [dual_zero ((P.fin M hM a 0).2 (Nat.pos_of_ne_zero ha)) φ, map_zero]⟩
  | k + 1 => by
    obtain ⟨w, hw⟩ := solution P E hF hM o ho hv k
    obtain ⟨z, hz⟩ := E.cup_ex M w v
    exact ⟨z, pure_cup P hF hM hz hw hv⟩
end CrystallineSemistableComparison.HT
