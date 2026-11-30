-- Prove2me | solution 1 for PositivityTheory.Xgp.W.IsPt.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:46:45.714609+00:00
-- url     : https://prove2.me/submissions/c87896a5-001d-41fd-9d5a-b76d140234f2

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_37.hex_a4.Thm_PositivityTheory_Xgp_W_isPt_of_homog
import Theorems.hex_93.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_aeval_comp_ringHom
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isMultiHomog_rename_block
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L}
namespace PositivityTheory.Xgp.W
namespace IsPt
theorem _root_.solution {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ']
    {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k} (hb : IsBlockMap κ v) (φ : Φ →+* Φ') {y' : (Σ k, ι' k) → Φ'}
    (hy : y' ∘ v = φ ∘ y) {z' : (Σ k, ι' k) → L} (hz : IsPt y' z') : IsPt y (z' ∘ v) := by
  refine isPt_of_homog (fun k => ?_) fun f d hf h0 => ?_
  · obtain ⟨i, hi⟩ := hz.1 (κ k)
    obtain ⟨⟨k', i'⟩, e⟩ := hb.2.2.2 ⟨κ k, i⟩ ⟨k, rfl⟩
    have : k' = k := hb.1 (by have := hb.2.2.1 ⟨k', i'⟩; rw [e] at this; exact this.symm)
    subst this
    exact ⟨i', by show z' (v _) ≠ 0; rwa [e]⟩
  · rw [← aeval_rename]
    refine hz.2 _ ((mem_iff_of_homog (CPts.isMultiHomog_rename_block hb hf)).2 ?_)
    rw [aeval_rename, hy, CPts.aeval_comp_ringHom, h0, map_zero]
end IsPt
end PositivityTheory.Xgp.W
