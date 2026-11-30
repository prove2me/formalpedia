-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.holoOn_locMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:56:48.940171+00:00
-- url     : https://prove2.me/submissions/ad20924d-e4ae-4fae-b5f0-587df395ecb7

import Mathlib
import Definitions.hex_61.hex_00.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnPot
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_f5.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_HoloOnLocMono
import Theorems.hex_47.hex_0d.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_const
import Theorems.hex_99.hex_0a.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_coord
import Theorems.hex_5a.hex_82.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_holoOn_prod
import Theorems.hex_28.hex_35.Thm_ReciprocityTheory_AnForm_M_holoOn_const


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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open Filter Topology
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution {e nb : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ) (σ : Fin nb → Option (Fin e)) :
    A.HoloOn ψ.source (locMono ψ σ) := by
  unfold locMono
  refine holoOn_prod A Finset.univ (f := fun k y => match σ k with
    | some i => ψ y i
    | none => 1) fun k _ => ?_
  cases σ k with
  | none => exact holoOn_const A _ 1
  | some i => exact holoOn_coord A hψ i
end PositivityTheory.Xgp.c_bm_exists_boundary
