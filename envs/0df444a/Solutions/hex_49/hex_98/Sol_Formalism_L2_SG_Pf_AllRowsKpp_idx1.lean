-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.idx1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:21:25.078952+00:00
-- url     : https://prove2.me/submissions/51f7667a-e540-4276-b39a-54fa7f4d17a7

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_e4.hex_db.Thm_Formalism_L2_SG_Pf_AllRowsKpp_ker1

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
theorem _root_.solution (hS : Function.Surjective (rhoX X)) :
    (KgSub X).relIndex (KSub X.B.I) = Fintype.card (G0g D.nd) := by
  rw [Subgroup.relIndex, ker1, Subgroup.index_ker, MonoidHom.range_eq_top.2 hS, Subgroup.card_top,
    Nat.card_eq_fintype_card]
end Formalism.L2.SG.Pf.AllRowsKpp
