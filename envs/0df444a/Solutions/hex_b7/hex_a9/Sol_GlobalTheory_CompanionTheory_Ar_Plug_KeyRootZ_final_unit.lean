-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ.final_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:05:16.318584+00:00
-- url     : https://prove2.me/submissions/eafbe891-7ba3-43a8-a666-5d38bf653f23

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_3c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginRootIndexBound
import Definitions.hex_ba.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TriangularSpanCoeffRatio
import Definitions.hex_85.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangular
import Definitions.hex_fb.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapLieModelLatticeStatement
import Definitions.hex_1b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousAlongEmbeddingFamilies
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_26.hex_ef.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLocalChartCentre
import Definitions.hex_09.hex_e2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_SubringSpecMorphismExt
import Definitions.hex_4f.hex_a0.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieLatticeLocalRing
import Definitions.hex_a4.hex_ef.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieModelLocalSubringAction
import Definitions.hex_b2.hex_48.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EigenLatticeDecomposition
import Definitions.hex_3d.hex_3f.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieLatticeActionStable
import Definitions.hex_7b.hex_e4.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ConstantRegularAwayFibres
import Definitions.hex_38.hex_8b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenericFrameRootOrigin
import Theorems.hex_00.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Plug_KeyRootZ_zpow_unit_mem
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open AlgebraicGeometry CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ
namespace GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ
theorem _root_.solution {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {D t m c₁ c₂ : Ω} {n : ℤ} (hn : n = 1 ∨ n = -1)
    (hD : D ≠ 0) (ht : t ≠ 0) (hm : m ≠ 0) (e₁ : D = c₁ * t) (e₂ : t = c₂ * D) (h₁ : c₁ ∈ V) (h₂ : c₂ ∈ V)
    (u₁ : m * t ^ (-n) ∈ V) (u₂ : (m * t ^ (-n))⁻¹ ∈ V) : ∃ v : Vˣ, D ^ n = ((v : V) : Ω) * m := by
  have hc : c₁ * c₂ = 1 := by
    have h : (c₁ * c₂) * D = 1 * D := by
      rw [one_mul, mul_assoc, ← e₂, ← e₁]
    exact mul_right_cancel₀ hD h
  obtain ⟨p₁, p₂⟩ := zpow_unit_mem V.toSubring h₁ h₂ hc hn
  have p₁' : c₁ ^ n ∈ V := p₁
  have p₂' : (c₁ ^ n)⁻¹ ∈ V := p₂
  have hc0 : c₁ ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have hv : c₁ ^ n * (m * t ^ (-n))⁻¹ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hc0) (inv_ne_zero (mul_ne_zero hm (zpow_ne_zero _ ht)))
  have m₁ : c₁ ^ n * (m * t ^ (-n))⁻¹ ∈ V := mul_mem p₁' u₂
  have m₂ : (c₁ ^ n * (m * t ^ (-n))⁻¹)⁻¹ ∈ V := by
    rw [mul_inv, inv_inv]
    exact mul_mem p₂' u₁
  refine ⟨⟨⟨_, m₁⟩, ⟨_, m₂⟩, Subtype.ext (mul_inv_cancel₀ hv), Subtype.ext (inv_mul_cancel₀ hv)⟩, ?_⟩
  show D ^ n = c₁ ^ n * (m * t ^ (-n))⁻¹ * m
  rw [e₁, mul_zpow, mul_inv, zpow_neg, inv_inv, mul_assoc, mul_comm m⁻¹, mul_assoc, inv_mul_cancel₀ hm, mul_one]
end GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ
