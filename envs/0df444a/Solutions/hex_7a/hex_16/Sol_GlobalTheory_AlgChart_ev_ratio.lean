-- Prove2me | solution 1 for GlobalTheory.AlgChart.ev_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:48:10.654675+00:00
-- url     : https://prove2.me/submissions/ab1600c1-9a8d-4bb1-a50c-c1a4b3700683

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_42.hex_cb.Thm_GlobalTheory_AlgChart_jacMat_res
import Theorems.hex_be.hex_a6.Thm_GlobalTheory_AlgChart_det_jacMat_coords_eq_transitionJacobianDet
import Theorems.hex_60.hex_28.Thm_GlobalTheory_AlgChart_ev_coeff_dOn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
open GlobalTheory.AlgChart
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ} (c c' : AlgChart p σ D)
namespace GlobalTheory.AlgChart
theorem _root_.solution {y : CxPts p σ} (hy : y ∈ c.e.source) (hy' : y ∈ c'.e.source) :
    ev p σ _ (c.isFrame.ratio c'.isFrame).val y = transDet c.e c'.e y := by
  have hW : y ∈ ptsIn p σ (c.U ⊓ c'.U) := mem_ptsIn_inf.2 ⟨c.source_subset hy, c'.source_subset hy'⟩
  rw [← c.det_jacMat_coords_eq_transitionJacobianDet c' hy hy', ← c.jacMat_res inf_le_right _ hy hW,
    ← c.ev_coeff_dOn inf_le_left _ hy hW, ← resForm_dOn]
  rfl
end GlobalTheory.AlgChart
