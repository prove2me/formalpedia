-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.cg_oneS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:41:04.492075+00:00
-- url     : https://prove2.me/submissions/daa689df-f128-44a2-9960-504083d7b140

import Mathlib
import Definitions.hex_24.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_CupZnApply
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_ReductionChangeLevel
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Definitions.hex_9d.hex_9a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_CupGood
import Theorems.hex_13.hex_fb.Thm_CrystallineSemistableComparison_CupAbs_om_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) (M : Model l K) (s : ℕ)
  (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c))
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (n : ℕ) : (M.HS false 0).r n (CH.oneH (B.OcA (B.schFn M.p) (okToOC l K) false (n + 1))) =
    CH.oneH (B.OcA (B.schFn M.p) (okToOC l K) false n) :=
  CrystallineSemistableComparison.CupAbs.om_one _ _ _
end CrystallineSemistableComparison.Pb.Kap
