-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ConeCech.resB_cup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:08:47.70837+00:00
-- url     : https://prove2.me/submissions/30077f36-cc5d-4b96-96d0-93bf4016ecb6

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
variable {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R) {U V : ObjectProperty C}
theorem solution (h : V ≤ U) {p q n : ℕ} (e : p + q = n) (a : CH.Cn (CH.modF (U.ι ⋙ A)) p) (b : CH.Cn (CH.modF (U.ι ⋙ A)) q) :
    resB A h ((CH.mulP _).cupC e a b) = (CH.mulP _).cupC e (resB A h a) (resB A h b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
