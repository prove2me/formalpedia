-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.pow_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:24:31.857571+00:00
-- url     : https://prove2.me/submissions/f385be29-cb09-44d1-97e7-528698435c4f

import Mathlib
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_0d.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_CrystallineDeRhamFirstChernExists
import Definitions.hex_e8.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Pull
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_eb.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SumCoord
import Theorems.hex_fe.hex_7b.Thm_CrystallineSemistableComparison_B_compatH
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Limits GlobalTheory.LogCris GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {M : Model l K} (a : (dat Amp).Ch M) (x : ((dat Amp).H a).N 2) :
    ∀ k : ℕ, ∃ z : ((dat Amp).H a).N (2 * k), IsPow (N := ((dat Amp).H a).N) ((dat Amp).H a).one ((dat Amp).H a).cup x k z
  | 0 => ⟨(⟨fun n => CH.oneH _, fun n => (B.compatH l).one _ _ false n.le_succ⟩ : (M.HS false 0).lim), fun _ => rfl⟩
  | k + 1 => by
    obtain ⟨y, hy⟩ := solution a x k
    refine ⟨(⟨fun n => (CH.mulP (B.OcA (B.schFn M.p) (okToOC l K) false n)).cup rfl ((show (M.HS false (2 * k)).lim from y).1 n)
      ((show (M.HS false 2).lim from x).1 n), fun n => ?_⟩ : (M.HS false (2 * k + 2)).lim), y, hy, fun _ => rfl⟩
    refine ((B.compatH l).cup _ _ false n.le_succ rfl _ _).trans ?_
    exact congrArg₂ _ ((show (M.HS false (2 * k)).lim from y).2 n) ((show (M.HS false 2).lim from x).2 n)
end CrystallineSemistableComparison.Pb
