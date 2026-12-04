-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.DefiniteUnitary.csum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:20.394221+00:00
-- url     : https://prove2.me/submissions/3d8c56d9-53e8-4b63-9679-c0a93fc7c8c7

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteUnitaryAction_isUnitaryAt_iff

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
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
namespace DefiniteUnitary
theorem _root_.solution (h : DefiniteUnitary A) :
    (∀ t g (f f' : (A.MtildeCSD t).Forms), (A.MtildeCSD t).csum (A.leftGroupActionRight t g f : _ → _) (A.leftGroupActionRight t g f' : _ → _) =
      (A.MtildeCSD t).csum (f : _ → _) (f' : _ → _)) ∧
    ∀ i t g (f f' : (A.MtCSD i t).Forms), (A.MtCSD i t).csum (A.leftGroupActionLift i t g f : _ → _) (A.leftGroupActionLift i t g f' : _ → _) =
      (A.MtCSD i t).csum (f : _ → _) (f' : _ → _) :=
  ⟨fun t => (isUnitaryAt_iff _ _ D.starLL_cx _).1 (h.what₂ t _), fun i t => (isUnitaryAt_iff _ _ D.starLL_cx _).1 (h.lifts i t _)⟩
end DefiniteUnitary
end GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
