-- Prove2me | solution 1 for GlobalTheory.T.absolutely_closed_unit_coefficient_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:04:09.551985+00:00
-- url     : https://prove2.me/submissions/e827a109-603c-4fbe-99a0-ffd33816c2af

import Mathlib
import Definitions.hex_8b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRoot
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_7e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRootStatement
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CompanionTheory_UnitRoot_exists_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Type} [CommRing S] , Aic S → (∀ a b : S, IsUnit (a + b) → IsUnit a ∨ IsUnit b) → ∀ (Q : Polynomial S) (i : ℕ), Q.coeff 0 = 1 → 0 < i → IsUnit (Q.coeff i) → ∃ y, Q.eval y = 0 := by
  first | exact @GlobalTheory.CompanionTheory.UnitRoot.exists_root | exact GlobalTheory.CompanionTheory.UnitRoot.exists_root | (intros; apply GlobalTheory.CompanionTheory.UnitRoot.exists_root <;> assumption)
end _root_.GlobalTheory.T
