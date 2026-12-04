-- Prove2me | solution 1 for Formalism.L2.SG.Pf.EquivPf.local_equivalence_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:39.720881+00:00
-- url     : https://prove2.me/submissions/63865386-2dee-4974-bfdd-eba0cd55028d

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Theorems.hex_ca.hex_39.Thm_Formalism_L2_SG_Pf_EquivPf_equivClause

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.EquivPf
variable {k r : ℕ}
open Formalism.L2.SG.Pf.WuDec
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.Pf.EquivPf
theorem _root_.solution : Formalism.L2.SG.Pf.LocF.EquivAll := fun D X θ C => equivClause C
end Formalism.L2.SG.Pf.EquivPf
