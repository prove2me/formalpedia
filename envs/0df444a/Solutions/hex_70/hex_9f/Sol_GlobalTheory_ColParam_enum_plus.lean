-- Prove2me | solution 1 for GlobalTheory.ColParam.enum_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:11:32.702008+00:00
-- url     : https://prove2.me/submissions/8c0b4cf1-dcc6-462d-a1e6-794c8d994793

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeights
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColParam
open GlobalTheory.Grid Finset
namespace GlobalTheory.ColParam
theorem _root_.solution {n : ℕ} {E : Finset ℚ} {lam : Fin n → ℝ} {ε : Fin n → Bool}
    (h : Formalism.L2.Theta.IsEnum (GlobalTheory.SignedHC.plus E) lam ε) :
    ε = Formalism.MainNotions.S.allPos n ∧ E.card = n ∧ ∀ x : ℝ, x ∈ Set.range lam ↔ ∃ y ∈ E, x = (y : ℝ) := by
  obtain ⟨hl, q, hq, hS⟩ := h
  have hmem : ∀ a, q a ∈ E ∧ ε a = true := fun a => by
    have : (q a, ε a) ∈ GlobalTheory.SignedHC.plus E := by rw [hS]; exact mem_image_of_mem _ (mem_univ a)
    exact GlobalTheory.SignedHC.mem_plus.1 this
  have hinj : Function.Injective fun a => (q a, ε a) := by
    intro a b hab
    have h1 : q a = q b := congrArg Prod.fst hab
    apply hl.injective
    rw [hq, hq, h1]
  refine ⟨funext fun a => by rw [(hmem a).2]; rfl, ?_, ?_⟩
  · have h1 : (GlobalTheory.SignedHC.plus E).card = E.card :=
      card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
    rw [← h1, hS, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro x
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨q a, (hmem a).1, hq a⟩
    · rintro ⟨y, hy, rfl⟩
      have : (y, true) ∈ GlobalTheory.SignedHC.plus E := GlobalTheory.SignedHC.mem_plus.2 ⟨hy, rfl⟩
      rw [hS] at this
      obtain ⟨a, -, ha⟩ := mem_image.1 this
      exact ⟨a, by rw [hq]; congr 1; exact congrArg Prod.fst ha⟩
end GlobalTheory.ColParam
