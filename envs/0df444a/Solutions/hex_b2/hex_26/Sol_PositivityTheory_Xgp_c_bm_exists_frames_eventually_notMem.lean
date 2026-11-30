-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_frames.eventually_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:12:35.537497+00:00
-- url     : https://prove2.me/submissions/6534497c-112a-43b5-b0df-6b9f6a3a1a87

import Mathlib
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
import Theorems.hex_a6.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_PB_form_mem_mCoordIdeal_iff
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_frames
open MvPolynomial Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgp.c_bm_exists_frames
theorem _root_.solution {h : MRing ι} {d : K → ℕ} (hh : IsMultiHomog h d) {w₀ : (Σ k, ι k) → ℂ}
    (h0 : h ∉ mCoordIdeal w₀) : ∀ᶠ w in 𝓝 w₀, h ∉ mCoordIdeal w := by
  have hiff : ∀ w : (Σ k, ι k) → ℂ, h ∈ mCoordIdeal w ↔
      MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) h) = 0 := by
    intro w
    rw [form_mem_mCoordIdeal_iff w hh, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]
  have hc : Continuous fun w : (Σ k, ι k) → ℂ => MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) h) :=
    MvPolynomial.continuous_eval _
  have h0' : MvPolynomial.eval w₀ (MvPolynomial.map (Int.castRingHom ℂ) h) ≠ 0 := fun e => h0 ((hiff w₀).mpr e)
  filter_upwards [hc.continuousAt.eventually_ne h0'] with w hw
  exact fun hm => hw ((hiff w).mp hm)
end PositivityTheory.Xgp.c_bm_exists_frames
