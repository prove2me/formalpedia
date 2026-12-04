-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.wt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:15.184309+00:00
-- url     : https://prove2.me/submissions/c7f6d935-dfab-4812-91d9-c943074aab4a

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)
namespace GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
theorem _root_.solution (c : S.Cl) : (S.wt c : ℂ) ≠ 0 := by
  have : 0 < S.wt c := Fintype.card_pos
  exact_mod_cast this.ne'
end GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
