-- Prove2me | solution 1 for GlobalTheory.T.heisenbergCombination_extendByZero_target_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:13:43.375277+00:00
-- url     : https://prove2.me/submissions/b559fcf0-f3e0-46fc-b0a4-7bec7da63493

import Mathlib
import Definitions.hex_43.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationExtendByZeroTargetSlice
import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_18.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationExtendByZeroTargetSliceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_66.hex_2b.Thm_GlobalTheory_FinPl_ExtZero_comb_extT_resT_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer InDual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S A L T : HSp D) (o : OrthDec S A L) (c : WO T A →₀ ℂ) (f : WO T S → ℂ) (y : WO T L) (w : WO T A), comb ψ T A c (fun w' => f ((o.resT T).symm (w', y))) w = comb ψ T S (extT o T c) f ((o.resT T).symm (w, y)) := by
  first | exact @GlobalTheory.FinPl.ExtZero.comb_extT_resT_symm | exact GlobalTheory.FinPl.ExtZero.comb_extT_resT_symm | (intros; apply GlobalTheory.FinPl.ExtZero.comb_extT_resT_symm <;> assumption)
end _root_.GlobalTheory.T
