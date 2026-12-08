-- Prove2me | solution 1 for GlobalTheory.T.level_tower_rapid_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:02:44.094088+00:00
-- url     : https://prove2.me/submissions/4350896b-4155-46c4-8d60-d980e0828a3c

import Mathlib
import Definitions.hex_24.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelTowerRapidDecay
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_aa.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelTowerRapidDecayStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_77.hex_be.Thm_GlobalTheory_SepRows_RowRapidPf_rowRapid


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → RowTower → RowRapid := by
  first | exact @GlobalTheory.SepRows.RowRapidPf.rowRapid | exact GlobalTheory.SepRows.RowRapidPf.rowRapid | (intros; apply GlobalTheory.SepRows.RowRapidPf.rowRapid <;> assumption)
end _root_.GlobalTheory.T
