-- Prove2me | solution 1 for GlobalTheory.ApproxModel.exists_cInfAt_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T06:55:59.319762+00:00
-- url     : https://prove2.me/submissions/da129853-a5e7-4813-9688-d849ce51710e

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetricsStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNormsStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentMetricFromSectionStatement
import Definitions.hex_52.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundedLocallyIntegrableStatement
import Definitions.hex_80.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerPotentialLocallyIntegrableBoundStatement
import Definitions.hex_36.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothlyStatement
import Definitions.hex_90.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInducedMetricApproximation
import Theorems.hex_8d.hex_51.Thm_GlobalTheory_ApproxModel_cInfAt_sum
import Theorems.hex_14.hex_e7.Thm_GlobalTheory_ApproxModel_eventually_cInfAt_regFund
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_05.hex_ee.Thm_GlobalTheory_Mean4O_Setup_CoreWith_reg_eq
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_ShFam_Pad_CoordAt_const_mul
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_ShFam_Pad_IsBetti_const_mul
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_ShFam_Pad_IsCoord_const_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ApproxModel
open GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CoverNorm GlobalTheory.Cartier
variable {D : D7} {O : Setup D} {x : ToroidalCompactificationData O.s} {P : PolOf x O.Φ} {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y}
namespace GlobalTheory.ApproxModel
theorem _root_.solution (hC : O.Core) (h : O.Reads A T H) (hS : ∀ c, (T.F c).Size) (hM : ∀ c, (T.M c).FromSec) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ c σ u y, CInfAt (O.met.reg c σ u t) y := by
  obtain ⟨x, P, hc⟩ := hC
  have : Finite O.s.Comp := inferInstanceAs (Finite O.Y.Comp)
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c σ τ i y, CInfAt (P.regFund c σ τ i t) y :=
    eventually_all.2 fun c => eventually_all.2 fun σ => eventually_all.2 fun τ => eventually_all.2 fun i =>
      eventually_cInfAt_regFund hc h c (hS c) (hM c) σ τ i
  obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 H
  refine ⟨δ, hδ, fun t h₀ h₁ c σ u y => ?_⟩
  rw [hc.reg_eq]
  exact cInfAt_sum _ fun τ => cInfAt_sum _ fun i => (H ⟨h₀, h₁⟩ c σ τ i y).const_mul _
end GlobalTheory.ApproxModel
