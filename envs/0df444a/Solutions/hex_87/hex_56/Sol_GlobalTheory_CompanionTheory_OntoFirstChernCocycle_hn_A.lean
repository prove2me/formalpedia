-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.hn_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:13:33.560579+00:00
-- url     : https://prove2.me/submissions/f5763b8a-a910-419e-8577-7b0a97b93216

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
import Theorems.hex_9e.hex_9c.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_lf_nat
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
variable {D : E.LineData Y} {ι : Type} {U : ι → Y.Opens}
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (σ : ∀ α, (U α : Scheme.{0}) ⟶ D.Y) (α : ι) {c c' : (inU q (U α)).FullSubcategory} (φ : c ⟶ c') :
    qm ((inU q (U α)).ι.map φ) ≫ eA σ α c = eA σ α c' := by
  rw [eA, eA, ← Category.assoc]
  exact congrArg (· ≫ σ α) (lf_nat φ.hom c.property c'.property)
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
