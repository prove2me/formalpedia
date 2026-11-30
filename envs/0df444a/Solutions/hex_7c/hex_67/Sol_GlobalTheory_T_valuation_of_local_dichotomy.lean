-- Prove2me | solution 1 for GlobalTheory.T.valuation_of_local_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:21.16539+00:00
-- url     : https://prove2.me/submissions/83ec426f-19bd-485c-b021-fce4edf0abea

import Mathlib
import Definitions.hex_68.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationOfLocalDichotomy
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_4a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationOfLocalDichotomyStatement
import Theorems.hex_3f.hex_ae.Thm_GlobalTheory_CompanionTheory_Idem_val_of_dich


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
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S), (∀ m : Ideal S, m.IsMaximal → Dich (Ideal.Quotient.mk (compI m) ϖ)) → Val ϖ := by
  first | exact @GlobalTheory.CompanionTheory.Idem.val_of_dich | exact GlobalTheory.CompanionTheory.Idem.val_of_dich | (intros; apply GlobalTheory.CompanionTheory.Idem.val_of_dich <;> assumption)
end _root_.GlobalTheory.T
