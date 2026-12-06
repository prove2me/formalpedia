-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.e_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:35.523866+00:00
-- url     : https://prove2.me/submissions/cebde674-d92b-44a5-b420-e382be87dd85

import Mathlib
import Definitions.hex_26.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_MulSubMulTo
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_0b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_H1LiftNaturality
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Theorems.hex_b1.hex_7d.Thm_CrystallineSemistableComparison_GlueE_padic_smul
import Theorems.hex_8e.hex_f3.Thm_CrystallineSemistableComparison_HT_kill_MH
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem solution (e : E.EtFam l K) (M : Model l K) (j n : ℕ) (z : ℤ_[l]) (v : M.T j) :
    e M n j ((z • v).lev n) = _root_.CrystallineSemistableComparison.HT.zA l z • e M n j (v.lev n) :=
  ((congrArg (e M n j) (GlobalTheory.EtC.HtL.smul_eq l n n le_rfl M.spc j 0 z (v.1 n))).trans (map_nsmul (e M n j) _ _)).trans
    (GlueE.padic_smul (_root_.CrystallineSemistableComparison.HT.zA l) n _ (kill_MH M.P n j _) z).symm
