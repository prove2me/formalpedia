-- Prove2me | solution 1 for GlobalTheory.ExportCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:08:13.268012+00:00
-- url     : https://prove2.me/submissions/5ce98715-1fb3-4dc3-be10-5a4c265b93cd

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_ExportCompare_exportAt_iff
import Theorems.hex_1a.hex_64.Thm_GlobalTheory_ExportCompare_export_of_all_conjugates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.ExportCompare
theorem _root_.solution (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (E : Formalism.MainNotions.IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ)
    (hE : ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b, E.Dat0 i j b = Set.univ)
    (hQ : ∀ i, D.ntw.NonzeroIndexPlace i → AwaySpans D.nexp i) :
    (ToricLatticeDenominators.aux₃ D bkP N0 ↔
      (∀ i, D.ntw.NonzeroIndexPlace i → SetHyp (Formalism.MainNotions.BlochKatoReduction.pin bkP) i → RankAt D.nexp E i) ∧ ExportAllConjugates D bkP E N0) ∧
    (ToricLatticeDenominators.aux₃ D bkP N0 → Formalism.MainNotions.IntegralHeckeForms.aux₃ D bkP E N0) := by
  have h : ToricLatticeDenominators.aux₃ D bkP N0 ↔
      (∀ i, D.ntw.NonzeroIndexPlace i → SetHyp (Formalism.MainNotions.BlochKatoReduction.pin bkP) i → RankAt D.nexp E i) ∧ ExportAllConjugates D bkP E N0 := by
    have := fun i hi => exportAt_iff (Formalism.MainNotions.BlochKatoReduction.pin bkP) E N0 i (hE i hi) (hQ i hi)
    exact ⟨fun h => ⟨fun i hi => ((this i hi).1 (h i hi)).1, fun i hi => ((this i hi).1 (h i hi)).2⟩,
      fun h i hi => (this i hi).2 ⟨h.1 i hi, h.2 i hi⟩⟩
  exact ⟨h, fun h' => export_of_all_conjugates (h.1 h').2⟩
end GlobalTheory.ExportCompare
