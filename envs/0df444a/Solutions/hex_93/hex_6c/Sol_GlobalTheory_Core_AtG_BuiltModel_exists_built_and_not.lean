-- Prove2me | solution 1 for GlobalTheory.Core.AtG.BuiltModel.exists_built_and_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:11:15.131768+00:00
-- url     : https://prove2.me/submissions/eab79c40-eee9-4af7-a0c5-3569923450ac

import Mathlib
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsBuiltAndNot
import Theorems.hex_1f.hex_8e.Thm_GlobalTheory_Core_AtG_BuiltModel_exists_builtG
import Theorems.hex_e8.hex_de.Thm_GlobalTheory_Core_AtG_BuiltModel_not_builtG_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG GlobalTheory.Core.AtG.BuiltModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre}
namespace GlobalTheory.Core.AtG.BuiltModel
theorem _root_.solution : ∃ (D : D7) (EX EX' : ErrX D), BuiltG D EX ∧ ¬ BuiltG D EX' :=
  let ⟨D, EX, h⟩ := exists_builtG
  ⟨D, EX, negG EX, h, not_builtG_neg h⟩
end GlobalTheory.Core.AtG.BuiltModel
