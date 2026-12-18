-- Prove2me | solution 1 for GlobalTheory.BcRead.gdeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:04:57.791754+00:00
-- url     : https://prove2.me/submissions/4dd23e7a-3687-4ecf-bb86-c975506145d6

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_98.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ImaginaryRootNeZero
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Definitions.hex_c4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeOfInducedBundle
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_84.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedLinearStatement
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_b2.hex_d6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootSymSupport
import Theorems.hex_bc.hex_41.Thm_GlobalTheory_BcRead_norms_shift
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_ArSelfObj_selfInter_eq
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Published_ArCalc_arExists
import Theorems.hex_03.hex_1c.Thm_GlobalTheory_Published_ArCalc_arShift
import Theorems.hex_f4.hex_9d.Thm_GlobalTheory_Published_CycleHeights_arExists
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.SwapTrue GlobalTheory.CoverNorm GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.BcRead
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.BcRead
theorem _root_.solution (hA : ArCalc) (V : Cover Y) (M : TrueGeo.Model Y)
    (hM : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.X) {N : HermLB V.p} {N₀ : HermLB M.p} {f : Y.X → Y.Fn}
    {a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ} {l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ}
    (h : Norms V N f a l) (h₀ : Norms (Cover.ofModel M hM) N₀ f a l) : gdeg N Y.dim = V.deg * gdeg N₀ Y.dim := by
  have := M.ar.isIntegral
  obtain ⟨η, hη⟩ := (hA.arExists _ V.X V.p Y.dim V.ar).1 N
  obtain ⟨η₀, hη₀⟩ := (hA.arExists _ M.X M.p Y.dim M.ar).1 N₀
  have e₁ := GlobalTheory.ArSelfObj.selfInter_eq hA V M hM h h₀ ⟨η, hη, rfl⟩ ⟨η₀, hη₀, rfl⟩
  have e₂ := GlobalTheory.ArSelfObj.selfInter_eq hA V M hM (norms_shift h 1) (norms_shift h₀ 1)
    (hA.arShift _ V.X V.p Y.dim V.ar N _ 1 ⟨η, hη, rfl⟩) (hA.arShift _ M.X M.p Y.dim M.ar N₀ _ 1 ⟨η₀, hη₀, rfl⟩)
  have hd : ((Y.dim : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  linear_combination e₂ - e₁
end GlobalTheory.BcRead
