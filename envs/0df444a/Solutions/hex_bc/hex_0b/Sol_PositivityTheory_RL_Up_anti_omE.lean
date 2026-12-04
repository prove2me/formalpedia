-- Prove2me | solution 1 for PositivityTheory.RL.Up.anti_omE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:56.082271+00:00
-- url     : https://prove2.me/submissions/5cb9a094-f670-4e5f-bfea-882911936e6c

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH
import Theorems.hex_16.hex_c4.Thm_PositivityTheory_RL_Up_low_rai

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {P Q R S : ℕ}
namespace PositivityTheory.RL.Up
theorem _root_.solution (l l' : Ln P Q R S) : raiB l * lowB l' + lowB l' * raiB l = (2 : ℂ) • omE l l' := by
  rw [low_rai, omE]
  split_ifs <;> module
end PositivityTheory.RL.Up
