-- Prove2me | solution 1 for GlobalTheory.IsotOrth.sg_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:51:02.012831+00:00
-- url     : https://prove2.me/submissions/0df0693e-b999-4b85-8a34-47390eda5498

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IsotOrth
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.IsotOrth
theorem _root_.solution (π : FinTyp L n) (W : Submodule ℂ π.S) (hW : ∀ g, ∀ f ∈ W, sg π g f ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hinv : ∀ h, ∀ f ∈ W.map π.S.subtype, rt L n h f ∈ W.map π.S.subtype := by
    rintro h _ ⟨f, hf, rfl⟩
    exact ⟨_, hW h f hf, rfl⟩
  rcases π.irr _ (Submodule.map_subtype_le _ _) hinv with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have : (x : GAf L n → ℂ) ∈ W.map π.S.subtype := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact Subtype.ext this
  · right
    rw [eq_top_iff]
    intro x _
    have : (x : GAf L n → ℂ) ∈ W.map π.S.subtype := by rw [h]; exact x.2
    obtain ⟨w, hw, e⟩ := this
    have : w = x := Subtype.ext e
    exact this ▸ hw
end GlobalTheory.IsotOrth
