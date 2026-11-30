-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjPass.absolutely_closed_comparable_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:36.681493+00:00
-- url     : https://prove2.me/submissions/6eba71c0-bc86-48e8-a9e7-4d4dd4df8b35

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_d2.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectivePreservesClosednessComparability
import Theorems.hex_d4.hex_6e.Thm_GlobalTheory_CompanionTheory_SurjPass_aic_of_surjective
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_CompanionTheory_SurjPass_comparable_of_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjPass
namespace GlobalTheory.CompanionTheory.SurjPass
theorem _root_.solution : ∀ {S : Type} [CommRing S] {T : Type} [CommRing T] (φ : S →+* T),
    Function.Surjective φ → (Aic S → Aic T) ∧ (Val0 S → Val0 T) := by
  intro S _ T _ φ hφ
  exact ⟨aic_of_surjective φ hφ, comparable_of_surjective φ hφ⟩
end GlobalTheory.CompanionTheory.SurjPass
