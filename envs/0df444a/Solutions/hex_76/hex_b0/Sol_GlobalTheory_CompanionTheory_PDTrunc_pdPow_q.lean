-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDTrunc.pdPow_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:22.674157+00:00
-- url     : https://prove2.me/submissions/0e09e173-4fdf-46b0-9906-f1e73a564948

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_7f.hex_f9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_le_map_fil_9662c80eff6a
import Theorems.hex_d5.hex_b4.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_map_fil_le_414bebbff883


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
namespace GlobalTheory.CompanionTheory.PDTrunc
theorem _root_.solution (T : Thick (nlFun γ 0 X q κ)) {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    (qT T hs).pdPow r = (T.pdPow r).map (Ideal.Quotient.mk (T.pdPow s)) :=
  le_antisymm (FubiniStudyChowHeightFormula₂.Adr.Fil.fil_le_map_fil T.B T.J T.δ _ _ (qT T hs).δ _
      (Quotient.isDPMorphism T.δ (sub_inf T hs)) rfl r)
    (FubiniStudyChowHeightFormula₂.Adr.Fil.map_fil_le T.δ (qT T hs).δ _ (Quotient.isDPMorphism T.δ (sub_inf T hs)) r)
end GlobalTheory.CompanionTheory.PDTrunc
