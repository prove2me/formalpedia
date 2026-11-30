-- Prove2me | solution 1 for GlobalTheory.T.nilradical_translation_measure_preserving
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:02:48.692868+00:00
-- url     : https://prove2.me/submissions/ed7a580c-0e94-40e8-89e4-042d56fbf740

import Mathlib
import Definitions.hex_8e.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreserving
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_a7.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreservingStatement
import Theorems.hex_aa.hex_66.Thm_GlobalTheory_CompanionTheory_LocVan_nmul_measurePreserving


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (hW : W₁ ≤ W₂) [MeasurableSpace (nilrad W₁ W₂)]
  [BorelSpace (nilrad W₁ W₂)] (ν : Measure (nilrad W₁ W₂)) [ν.IsAddHaarMeasure] (Y : nilrad W₁ W₂),
  MeasurePreserving (nmul hW Y) ν ν := by
  first | exact @GlobalTheory.CompanionTheory.LocVan.nmul_measurePreserving | exact GlobalTheory.CompanionTheory.LocVan.nmul_measurePreserving | (intros; apply GlobalTheory.CompanionTheory.LocVan.nmul_measurePreserving <;> assumption)
end _root_.GlobalTheory.T
