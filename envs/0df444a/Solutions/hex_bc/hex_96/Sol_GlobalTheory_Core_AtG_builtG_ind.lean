-- Prove2me | solution 1 for GlobalTheory.Core.AtG.builtG_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:09:17.557099+00:00
-- url     : https://prove2.me/submissions/c0434a5a-f47c-49fa-a9a9-bc071dd745a1

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SumConsecutiveRanks
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG
open Formalism.BasicNotions NumberField GlobalTheory.Mem GlobalTheory.Mem.Col2
namespace GlobalTheory.Core.AtG
theorem _root_.solution {Q : ∀ D : D7, ErrX D → Prop}
    (H : ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)), I.Ok → I.JetsIn → I.Law0 l →
      ∀ EX : ErrX (I.rec7 l Z), EX.piG = X.piG → Q (I.rec7 l Z) EX) {D : D7} {EX : ErrX D} (h : BuiltG D EX) : Q D EX := by
  obtain ⟨B, X, I, l, Z, h1, h2, h3, e⟩ := h
  have e1 : D = I.rec7 l Z := congrArg Sigma.fst e
  subst e1
  exact H B X I l Z h1 h2 h3 EX (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
end GlobalTheory.Core.AtG
