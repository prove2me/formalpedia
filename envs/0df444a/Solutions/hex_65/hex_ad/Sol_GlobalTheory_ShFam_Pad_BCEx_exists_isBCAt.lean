-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.BCEx.exists_isBCAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:44.746678+00:00
-- url     : https://prove2.me/submissions/c7b3788b-2a5a-4664-8abd-60f701838052

import Mathlib
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPullbackOfNormalFlatProj
import Definitions.hex_07.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemBasesNonempty
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_9c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocalization
import Theorems.hex_ef.hex_56.Thm_GlobalTheory_ShFam_Pad_BCEx_exists_isBC
import Theorems.hex_2f.hex_94.Thm_GlobalTheory_ArcPull_exists_isBC
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.BCEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {p : ℕ} {W : ValuationSubring ℂ}
namespace GlobalTheory.ShFam.Pad.BCEx
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p) (Z : CodeAt S κ), ∃ Z', IsBCAt ct Z Z' := by
  intro D A N j S κ p ct Z
  have := ct.B.iso none
  exact exists_isBC ct.hp ct.hW Z (ct.B.X none) (ct.B.lvl none) (ct.B.ty none)
end GlobalTheory.ShFam.Pad.BCEx
