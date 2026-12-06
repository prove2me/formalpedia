-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmGlue.morV_pullC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:37:59.874346+00:00
-- url     : https://prove2.me/submissions/164ac0f8-65e0-47f7-b4da-5dfcdb930035

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Definitions.hex_aa.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupH0NormalCoboundary
import Definitions.hex_2d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMapEqMOm
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorId
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentativeRestrict
import Definitions.hex_49.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineSmoothFormsBijective
import Theorems.hex_43.hex_36.Thm_GlobalTheory_CompanionTheory_OmGlue_morV_G
import Theorems.hex_24.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_HodgePull___id_682ad1f11a4c
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmGlue
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.OmGlue
theorem _root_.solution (q : Z ⟶ Spec (CommRingCat.of K)) {P P' : ObjectProperty (Thick (smFun Z q))} (k : P' ≤ P) (a n : ℕ)
    (h : ∀ T, P' T → P ((smS (𝟙 Z) (Category.id_comp q)).G.obj T)) (z : CH.Cn (P.ι ⋙ G q a) n) :
    (morV (𝟙 Z) (Category.id_comp q) a h).pullC n z = (resU (G q a) k).pullC n z := by
  funext s
  have hs : s ⋙ (morV (𝟙 Z) (Category.id_comp q) a h).G = s ⋙ (resU (G q a) k).G := by
    rw [morV_G q k a h]
  exact (GlobalTheory.CompanionTheory.HodgePull.τ_id a _ _).trans (eq_of_heq (congr_arg_heq z hs))
end GlobalTheory.CompanionTheory.OmGlue
