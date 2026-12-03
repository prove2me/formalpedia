-- Prove2me | solution 1 for PositivityTheory.Xgp.W.elem_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:04:31.607622+00:00
-- url     : https://prove2.me/submissions/738f4561-29d4-4b1b-ad82-952c7e2f4219

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_ef.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutation
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_d5.hex_72.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
import Theorems.hex_b5.hex_aa.Thm_PositivityTheory_Xgp_W_elem_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg3
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {R : Type} [CommRing R] {N j : ℕ}
variable {a b ca cb : Fin N}
namespace PositivityTheory.Xgp.W
theorem _root_.solution (hS : ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j)) (t : R) :
    IsBlockDiag j (1 + Matrix.single cb ca t) := fun r c h => by
  rw [elem_apply, if_neg, if_neg, add_zero]
  · rintro ⟨rfl, rfl⟩; exact h hS.symm
  · rintro rfl; exact h Iff.rfl
end PositivityTheory.Xgp.W
