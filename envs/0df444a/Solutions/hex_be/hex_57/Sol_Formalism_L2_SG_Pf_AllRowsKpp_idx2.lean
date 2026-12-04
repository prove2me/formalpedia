-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.idx2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:13.001625+00:00
-- url     : https://prove2.me/submissions/b9eff9f9-ecba-4d68-a25e-1b0004b9211e

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_00.hex_a0.Thm_Formalism_L2_SG_Pf_AllRowsKpp_ker2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
variable {X}
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution : (KgSub X).relIndex (concreteLevelAdelicSubset X) = Nat.card (rho2 X).range := by
  rw [Subgroup.relIndex, ker2, Subgroup.index_ker]
end Formalism.L2.SG.Pf.AllRowsKpp
