-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.isValueAt_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:45:04.740952+00:00
-- url     : https://prove2.me/submissions/682c9808-2da5-4e25-8f81-94f4c64814c9

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
import Theorems.hex_13.hex_38.Thm_PositivityTheory_Xgp_c_bm_exists_hom_isValueAt_zpow
import Theorems.hex_68.hex_08.Thm_PositivityTheory_Xgp_c_bm_exists_hom_isValueAt_prod
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_coord_ne
import Theorems.hex_eb.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isValueAt_ratio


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
theorem _root_.solution (hw : w ∈ mcPts (mCoordIdeal x)) {c c' : ∀ k, ι k} (hc : ∀ k, w ⟨k, c k⟩ ≠ 0)
    (hc' : ∀ k, w ⟨k, c' k⟩ ≠ 0) (b : K → ℤ) :
    IsValueAt x ((∏ k, x ⟨k, c k⟩ ^ b k) / ∏ k, x ⟨k, c' k⟩ ^ b k) w (∏ k, (w ⟨k, c k⟩ / w ⟨k, c' k⟩) ^ b k) := by
  rw [← Finset.prod_div_distrib]
  refine isValueAt_prod _ _ _ fun k _ => ?_
  rw [← div_zpow]
  exact isValueAt_zpow hw (isValueAt_ratio (coord_ne hw (hc' k)) (hc' k)) (div_ne_zero (hc k) (hc' k)) _
end PositivityTheory.Xgp.c_bm_exists_hom
