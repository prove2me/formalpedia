-- Prove2me | solution 1 for GlobalTheory.FlipMatch.rankW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:24:56.907081+00:00
-- url     : https://prove2.me/submissions/a5e6fe03-025c-4152-b8bb-43dbfc00a5fc

import Mathlib
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.FlipMatch
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (G)
namespace GlobalTheory.FlipMatch
theorem _root_.solution (t : T) (i j : Fin D.R.m) (w : Pl D.host.E) : (spW G i j).rank = (locGrid G t w).rank (i + 1, j + 1) := by
  rw [rank_vertex G t w (X := ((i : ℕ) + 1, (j : ℕ) + 1)) ⟨Nat.succ_le_of_lt i.2, Nat.succ_le_of_lt j.2⟩]
end GlobalTheory.FlipMatch
