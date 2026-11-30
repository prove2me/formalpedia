-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_frames.eventually_goodAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:50:03.8004+00:00
-- url     : https://prove2.me/submissions/b505e23b-1499-48c6-9953-a54cd8e80f15

import Mathlib
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
import Theorems.hex_36.hex_84.Thm_PositivityTheory_Xgp_c_bm_exists_frames_X_notMem_iff
import Theorems.hex_de.hex_e2.Thm_PositivityTheory_Xgp_c_bm_exists_frames_eventually_regAt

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
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace PositivityTheory.Xgp.c_bm_exists_frames
theorem _root_.solution (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk)
    {w₀ : (Σ k, baseIdx ι M.blk k) → ℂ} (hF : M.GoodAt F (mCoordIdeal w₀)) :
    ∀ᶠ w in 𝓝 w₀, M.GoodAt F (mCoordIdeal w) := by
  obtain ⟨h1, h2, h3⟩ := hF
  have e1 : ∀ᶠ w in 𝓝 w₀, ∀ k, (X ⟨k, F.c k⟩ : MRing (baseIdx ι M.blk)) ∉ mCoordIdeal w := by
    refine Filter.eventually_all.2 fun k => ?_
    have h := (X_notMem_iff w₀ _).1 (h1 k)
    filter_upwards [(continuous_apply (⟨k, F.c k⟩ : Σ k, baseIdx ι M.blk k)).continuousAt.eventually
      (isOpen_ne.mem_nhds h)] with w hw
    exact (X_notMem_iff w _).2 hw
  have e2 : ∀ᶠ w in 𝓝 w₀, ∀ q I, RegAt M.x (mCoordIdeal w) (F.u q I) ∧ RegAt M.x (mCoordIdeal w) (F.u' I q) :=
    Filter.eventually_all.2 fun q => Filter.eventually_all.2 fun I =>
      (eventually_regAt (h2 q I).1).and (eventually_regAt (h2 q I).2)
  have e3 : ∀ᶠ w in 𝓝 w₀, ∀ p, M.blk p = none → F.υ p ≠ 0 ∧ RegAt M.x (mCoordIdeal w) (F.υ p) ∧
      RegAt M.x (mCoordIdeal w) (F.υ p)⁻¹ := by
    refine Filter.eventually_all.2 fun p => ?_
    by_cases hp : M.blk p = none
    · obtain ⟨a, b, c⟩ := h3 p hp
      filter_upwards [eventually_regAt b, eventually_regAt c] with w hb hc
      exact fun _ => ⟨a, hb, hc⟩
    · exact Filter.Eventually.of_forall fun _ h => absurd h hp
  filter_upwards [e1, e2, e3] with w a b c
  exact ⟨a, b, c⟩
end PositivityTheory.Xgp.c_bm_exists_frames
