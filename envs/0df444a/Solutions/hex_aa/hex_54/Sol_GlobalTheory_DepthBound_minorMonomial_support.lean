-- Prove2me | solution 1 for GlobalTheory.DepthBound.minorMonomial_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:49:51.130456+00:00
-- url     : https://prove2.me/submissions/7220d682-cfe3-4849-8bff-2ae5cf5e482c

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
import Theorems.hex_3e.hex_ae.Thm_GlobalTheory_LeadingMinors_det_X_mem_supported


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound
namespace GlobalTheory.DepthBound
theorem _root_.solution {k : Type} [CommRing k] {T : Type} [Fintype T] [DecidableEq T] {r : T → ℕ} {n : ℕ}
    (col : ∀ τ, Fin (r τ) → Fin n) (m : ∀ τ, Fin (r τ) → ℕ) (Z : T → Prop) (hm : ∀ t, ¬ Z t → ∀ s, m t s = 0)
    {mo : (Σ τ : T, Fin (r τ)) × Fin n →₀ ℕ} (hmo : mo ∈ (minorsP k col m).support) (l : Σ τ : T, Fin (r τ))
    (b : Fin n) (h : mo (l, b) ≠ 0) : Z l.1 ∧ ∃ i, col l.1 i = b := by
  have hS : minorsP k col m ∈ MvPolynomial.supported k
      {x : (Σ τ : T, Fin (r τ)) × Fin n | Z x.1.1 ∧ ∃ i, col x.1.1 i = x.2} := by
    refine Subalgebra.prod_mem _ fun τ _ => Subalgebra.prod_mem _ fun s _ => ?_
    by_cases hz : Z τ
    · exact Subalgebra.pow_mem _ (LeadingMinors.det_X_mem_supported _ _ fun a i => by exact ⟨hz, _, rfl⟩) _
    · rw [hm τ hz, pow_zero]; exact Subalgebra.one_mem _
  rw [MvPolynomial.mem_supported] at hS
  exact hS (Finset.mem_coe.2 ((MvPolynomial.mem_vars_iff_mem_support (l, b)).2
    ⟨mo, hmo, Finsupp.mem_support_iff.2 h⟩))
end GlobalTheory.DepthBound
