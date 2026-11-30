-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.log_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:35:52.554389+00:00
-- url     : https://prove2.me/submissions/3deaf1a2-22e8-4bb9-9a6d-17d4087524cb

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution {c c' : ∀ k, ι k} (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) (hc' : ∀ k, w ⟨k, c' k⟩ ≠ 0) (b : K → ℤ) :
    Real.log ‖∏ k, (w ⟨k, c k⟩ / w ⟨k, c' k⟩) ^ b k‖ =
      ∑ k, (b k : ℝ) * Real.log ‖w ⟨k, c k⟩‖ - ∑ k, (b k : ℝ) * Real.log ‖w ⟨k, c' k⟩‖ := by
  rw [norm_prod, Real.log_prod fun k _ => norm_ne_zero_iff.2 (zpow_ne_zero _ (div_ne_zero (hc k) (hc' k))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_zpow, Real.log_zpow, norm_div, Real.log_div (norm_ne_zero_iff.2 (hc k)) (norm_ne_zero_iff.2 (hc' k))]
  ring
end PositivityTheory.Xgp.c_bm_exists_hom
