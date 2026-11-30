-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle.finrank_of_vb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:54:08.97777+00:00
-- url     : https://prove2.me/submissions/0eb32292-50e2-4500-92e2-3d4a84a771fb

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_IsPullbackH2Structure
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_11.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyVectorBundleRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle
namespace GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle
theorem _root_.solution {k M : Type} [Field k] [AddCommGroup M] [Module k M] {n : ℕ} (h : VB k M n) :
    Module.finrank k M = n := by
  obtain ⟨hf, -, hr⟩ := h
  have e := hr ⊥
  rwa [Module.rankAtStalk_eq_finrank_of_free] at e
end GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle
