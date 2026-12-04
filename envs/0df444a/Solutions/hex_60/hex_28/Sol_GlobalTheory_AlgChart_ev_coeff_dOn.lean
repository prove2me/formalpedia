-- Prove2me | solution 1 for GlobalTheory.AlgChart.ev_coeff_dOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:40:37.092144+00:00
-- url     : https://prove2.me/submissions/40220523-c2c9-4194-bd49-74059809e161

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_5b.hex_5a.Thm_GlobalTheory_AlgChart_exists_forms_map
import Theorems.hex_42.hex_cb.Thm_GlobalTheory_AlgChart_jacMat_res
import Theorems.hex_be.hex_a6.Thm_GlobalTheory_AlgChart_det_jacMat_coords_eq_transitionJacobianDet
import Theorems.hex_72.hex_63.Thm_GlobalTheory_AlgChart_transDet_self
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {W : Y.Opens} (h : W ≤ c.U) (f : Fin D → Γ(Y, W)) {y : CxPts p σ}
    (hy : y ∈ c.e.source) (hW : y ∈ ptsIn p σ W) :
    ev p σ W (c.isFrame.coeff h (dOn p f)) y = (c.jacMat f y).det := by
  obtain ⟨W', hW', hyW, e⟩ := exists_isAffineOpen_le y.1 hW
  replace hyW : y ∈ ptsIn p σ W' := hyW
  obtain ⟨Λ, hΛ⟩ := c.exists_forms_map hy hyW
  have := congrArg Λ (c.isFrame.resForm_eq_coeff_smul h (dOn p f) hW' e)
  rw [map_smulₛₗ, resForm_dOn, resForm_dOn, hΛ, hΛ, c.jacMat_res _ _ hy hyW, c.jacMat_res _ _ hy hyW,
    c.det_jacMat_coords_eq_transitionJacobianDet c hy hy, c.transDet_self hy, smul_eq_mul, mul_one, ← ev_eq, ev_res _ hyW] at this
  exact this.symm
end GlobalTheory.AlgChart
