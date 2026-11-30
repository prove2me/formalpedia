-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MonicSplit.monic_splits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:17.926814+00:00
-- url     : https://prove2.me/submissions/9839f84b-7ab9-427f-83ce-9717bde8a662

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_12.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedPolynomialSplits
import Theorems.hex_39.hex_2c.Thm_GlobalTheory_CompanionTheory_MonicSplit_exists_multiset_of_natDegree_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MonicSplit
open Polynomial
namespace GlobalTheory.CompanionTheory.MonicSplit
theorem _root_.solution : ∀ {S : Type} [CommRing S], Aic S → ∀ P : Polynomial S, P.Monic →
    ∃ s : Multiset S, P = (s.map fun b => Polynomial.X - Polynomial.C b).prod := by
  intro S _ hS P hP
  exact exists_multiset_of_natDegree_eq hS _ P hP rfl
end GlobalTheory.CompanionTheory.MonicSplit
