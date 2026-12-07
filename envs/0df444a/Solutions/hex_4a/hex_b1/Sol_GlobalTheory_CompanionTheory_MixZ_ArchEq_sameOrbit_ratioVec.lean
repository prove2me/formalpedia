-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.ArchEq.sameOrbit_ratioVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:22.396718+00:00
-- url     : https://prove2.me/submissions/08e26a16-6a1a-4d16-9569-4c16c4ce8a23

import Mathlib
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_24.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadExists
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_10.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticoneStatement
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_e7.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheetB
import Definitions.hex_18.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrregularProjectionImageNull
import Theorems.hex_37.hex_4c.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_ratioVec_apply
import Theorems.hex_93.hex_0e.Thm_GlobalTheory_CompanionTheory_MPDict_SmoothRep_ev_rt
import Theorems.hex_6d.hex_64.Thm_GlobalTheory_CompanionTheory_MPDict_SmoothRep_mem_mchart
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ArchEq
open GlobalTheory.CompanionTheory.MPDict.SmoothRep (rt mem_mchart ev_rt)
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {D : ℕ}
namespace GlobalTheory.CompanionTheory.MixZ.ArchEq
theorem _root_.solution {X : Scheme.{0}} (i : X ⟶ MP ℤ m n) {p : ∀ k, Bk n k}
    {y : GlobalTheory.CxPts (i ≫ mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (H : Over i y z) (hp : ∀ k, z ⟨k, p k⟩ ≠ 0) :
    SameOrbit z (ratioVec i p y) := by
  refine ⟨fun k => z ⟨k, p k⟩, hp, funext fun q => ?_⟩
  rw [ratioVec_apply i H hp q, mul_div_cancel₀ _ (hp q.1)]
end GlobalTheory.CompanionTheory.MixZ.ArchEq
