-- Prove2me | solution 1 for GlobalTheory.Amp.UEmb.idx_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:15:16.696984+00:00
-- url     : https://prove2.me/submissions/7b266be8-2fc0-43ca-84f3-258c934e2dde

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb
namespace GlobalTheory.Amp.UEmb
theorem _root_.solution {k r : ℕ} (i : Fin (2 * r + k + 1)) :
    (∃ a, i = eI k r a) ∨ (∃ m, i = mI k r m) ∨ ∃ a, i = esI k r a := by
  obtain ⟨i, hi⟩ := i
  by_cases h1 : i < r
  · exact Or.inl ⟨⟨i, h1⟩, rfl⟩
  by_cases h2 : i ≤ r + k
  · exact Or.inr (Or.inl ⟨⟨i - r, by omega⟩, Fin.ext (show i = r + (i - r) by omega)⟩)
  · exact Or.inr (Or.inr ⟨⟨2 * r + k - i, by omega⟩, Fin.ext (show i = 2 * r + k - (2 * r + k - i) by omega)⟩)
end GlobalTheory.Amp.UEmb
