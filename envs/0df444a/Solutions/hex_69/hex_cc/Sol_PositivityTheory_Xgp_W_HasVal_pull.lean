-- Prove2me | solution 1 for PositivityTheory.Xgp.W.HasVal.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:34.605313+00:00
-- url     : https://prove2.me/submissions/15f2de97-55c2-4c11-bc6f-51ebed6bc144

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_93.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_aeval_comp_ringHom
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isMultiHomog_rename_block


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L}
namespace PositivityTheory.Xgp.W
namespace HasVal
theorem _root_.solution {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ']
    {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k} (hb : IsBlockMap κ v) (φ : Φ →+* Φ') {y' : (Σ k, ι' k) → Φ'}
    (hy : y' ∘ v = φ ∘ y) {z' : (Σ k, ι' k) → L} {s : Φ} {w : L} (h : HasVal y (z' ∘ v) s w) :
    HasVal y' z' (φ s) w := by
  obtain ⟨d, g, h, hg, hh, h0, e, ev⟩ := h
  refine ⟨_, rename v g, rename v h, CPts.isMultiHomog_rename_block hb hg, CPts.isMultiHomog_rename_block hb hh,
    by rwa [aeval_rename], ?_, by rwa [aeval_rename, aeval_rename]⟩
  rw [aeval_rename, aeval_rename, hy, CPts.aeval_comp_ringHom, CPts.aeval_comp_ringHom, e, map_mul]
end HasVal
end PositivityTheory.Xgp.W
