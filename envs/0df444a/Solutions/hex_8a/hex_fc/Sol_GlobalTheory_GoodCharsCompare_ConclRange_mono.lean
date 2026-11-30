-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.ConclRange.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:43.228443+00:00
-- url     : https://prove2.me/submissions/fe23cb33-559d-497c-bbad-107cf8749c68

import Mathlib
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues Formalism.MainNotions.PrimeDegreeVariant
variable {K G : Type} [Field K] [Group G]
namespace GlobalTheory.GoodCharsCompare
namespace ConclRange
theorem _root_.solution {σ : K →+* ℂ} {Y Y' : Set (G → ℂ)} (h : ConclRange σ Y) (hY : Y' ⊆ Y) : ConclRange σ Y' := by
  classical
  obtain ⟨h1, T, rfl⟩ := h
  let T' : GoodSet K G :=
    { S := {s : T.S // (fun t => σ (LinearMap.trace K (T.W s) (T.tau s t))) ∈ Y'}
      W := fun s => T.W s.1
      tau := fun s => T.tau s.1
      irr := fun s => T.irr s.1
      inj := fun s s' e => Subtype.ext (T.inj e) }
  refine ⟨fun Θ hΘ => h1 Θ (hY hΘ), T', Set.ext fun Θ => ⟨?_, fun hΘ => ?_⟩⟩
  · rintro ⟨s, rfl⟩
    exact s.2
  · obtain ⟨s, rfl⟩ := hY hΘ
    exact ⟨⟨s, hΘ⟩, rfl⟩
end ConclRange
end GlobalTheory.GoodCharsCompare
