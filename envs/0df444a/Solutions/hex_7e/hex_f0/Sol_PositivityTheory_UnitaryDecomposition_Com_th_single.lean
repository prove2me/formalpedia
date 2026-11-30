-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.th_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:30:15.609661+00:00
-- url     : https://prove2.me/submissions/1de31d6a-7382-4853-aabd-09d9859f85ad

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_72.hex_dd.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_Th_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V}
  {m : Fin (N + 1) → ℂ}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (u : ℂ) (l c : Fin (N + 1)) (v : V) :
    Th E u (Pi.single l v) c = ((-1 : ℂ) ^ ((l : ℕ) + (c : ℕ))) • qminor E l.succAbove c.succAbove u v := by
  rw [Th_apply, Finset.sum_eq_single l (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp), Pi.single_eq_same]
end PositivityTheory.UnitaryDecomposition.Com
