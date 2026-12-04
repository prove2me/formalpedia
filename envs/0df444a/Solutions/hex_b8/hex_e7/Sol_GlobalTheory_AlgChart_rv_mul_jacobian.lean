-- Prove2me | solution 1 for GlobalTheory.AlgChart.rv_mul_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:51:13.05194+00:00
-- url     : https://prove2.me/submissions/a717c756-fbac-40c6-bccf-88b69509166a

import Mathlib
import Definitions.hex_83.hex_ba.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_LintegralBallRpowLtTop
import Definitions.hex_67.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeI
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Theorems.hex_9c.hex_af.Thm_GlobalTheory_CxPts_rv_mul
import Theorems.hex_50.hex_15.Thm_GlobalTheory_CxPts_rv_ne_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open MeasureTheory ReciprocityTheory.L2DbarEstimates.Y
open scoped ENNReal
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
variable [SmoothOfRelativeDimension D p] {B : LB Y} (K : CanonLB p D) (φ : Weight p σ B)
  (f : (tens K.bundle B).ι → CxPts p σ → ℂ)
open GlobalTheory.AlgChart
variable (c c' : AlgChart p σ D) {y : CxPts p σ}
namespace GlobalTheory.AlgChart
theorem _root_.solution {a : K.bundle.ι} (hy : y ∈ ptsIn p σ c.U)
    (ha : y ∈ ptsIn p σ (K.bundle.U a)) : rv σ c.isFrame (K.isFrame a) y *
      ev p σ _ (K.jacobian a inf_le_left fun i => resG Y (inf_le_right : _ ⊓ c.U ≤ _) (c.x i)) y =
      1 := by
  have e : ev p σ _ (K.jacobian a inf_le_left fun i => resG Y (inf_le_right : _ ⊓ c.U ≤ _) (c.x i)) =
      rv σ (K.isFrame a) c.isFrame := by
    rw [CanonLB.jacobian, ← resForm_dOn]
    rfl
  rw [e, rv_mul _ _ _ hy ha hy]
  exact mul_left_cancel₀ (rv_ne_zero c.isFrame c.isFrame hy hy)
    ((rv_mul _ _ _ hy hy hy).trans (mul_one _).symm)
end GlobalTheory.AlgChart
