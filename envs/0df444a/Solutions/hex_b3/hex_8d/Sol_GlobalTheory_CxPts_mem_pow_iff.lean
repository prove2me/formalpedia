-- Prove2me | solution 1 for GlobalTheory.CxPts.mem_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:34.557575+00:00
-- url     : https://prove2.me/submissions/cb9adf16-1a16-4a88-b573-54380c9e2152

import Mathlib
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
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
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.CxPts
variable {A B : LB Y} {y : CxPts p σ} {U W : Y.Opens}
namespace GlobalTheory.CxPts
theorem _root_.solution {n : ℤ} {j : PUnit → B.ι} :
    y ∈ ptsIn p σ ((LB.LinComb B (fun _ => 𝟙 Y) fun _ => n).U j) ↔
      y ∈ ptsIn p σ (B.U (j PUnit.unit)) := by
  constructor
  · intro h
    exact mem_of_mem_linComb (m := fun _ => y) (fun _ => (Category.comp_id _).symm) h PUnit.unit
  · intro h
    rw [mem_ptsIn] at h ⊢
    exact Set.mem_iInter.2 fun _ => h
end GlobalTheory.CxPts
