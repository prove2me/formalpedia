-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx.inv_mem_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:42:13.967491+00:00
-- url     : https://prove2.me/submissions/8fda1df6-719c-4d03-978f-ad133a83b081

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero
import Definitions.hex_62.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicApproximationCompleteDvrStatement
import Definitions.hex_69.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralFrameSubalgebraRelayStatement
import Definitions.hex_fe.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChartNonzeroDenominatorStatement
import Definitions.hex_19.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightSectionComponentValue
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.FinTr GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx
namespace GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx
theorem _root_.solution {K : Type} [Field K] {A : Subring K} {a b g : K} (ha : a ≠ 0) (hb : b ∈ A) (hg : g⁻¹ ∈ A)
    (hne : g ≠ 0) (h : a * b = g) : a⁻¹ ∈ A := by
  have : a⁻¹ = b * g⁻¹ := by
    rw [← h]
    have hb0 : b ≠ 0 := fun h0 => hne (by rw [← h, h0, mul_zero])
    field_simp
  rw [this]
  exact A.mul_mem hb hg
end GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx
