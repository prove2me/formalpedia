-- Prove2me | solution 1 for GlobalTheory.EX.DQ.Model.tup_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:59:55.860444+00:00
-- url     : https://prove2.me/submissions/706551be-5e94-4043-92f6-bb701fd8d475

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
namespace GlobalTheory.EX.DQ.Model
theorem _root_.solution {D : D7} (h : TupUsedAt D) (hf : {w | D.what₂.muAt w ≠ D.what₂.mu0}.Finite) : Finite D.what₂.Tup := by
  have : (Set.univ : Set D.what₂.Tup) ⊆ insert D.what₂.mu0 (insert D.what₂.muStar (insert D.what₂.muStar'
      (D.what₂.muAt '' {w | D.what₂.muAt w ≠ D.what₂.mu0}))) := by
    intro μ _
    rcases h μ with h | h | h | ⟨w, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · by_cases h0 : D.what₂.muAt w = D.what₂.mu0
      · exact Or.inl (h.trans h0)
      · exact Or.inr (Or.inr (Or.inr ⟨w, h0, h.symm⟩))
  exact Set.finite_univ_iff.1 ((((hf.image _).insert _).insert _).insert _ |>.subset this)
end GlobalTheory.EX.DQ.Model
