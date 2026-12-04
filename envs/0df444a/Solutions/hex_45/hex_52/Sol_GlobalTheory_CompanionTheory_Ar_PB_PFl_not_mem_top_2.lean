-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.PB.PFl.not_mem_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:09:42.859552+00:00
-- url     : https://prove2.me/submissions/fbc77b9e-a09e-44fc-996c-0f4bfd6e59b1

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_32.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFromOrbitCharts
import Definitions.hex_18.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloMapOfLocalProductCharts
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionRegular
import Definitions.hex_38.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrability
import Definitions.hex_6a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeBound
import Definitions.hex_e9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalNormComparison
import Definitions.hex_ad.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PRhoContinuous
import Definitions.hex_27.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestriction
import Definitions.hex_75.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpen
import Definitions.hex_d2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CardPIdxEqChoose
import Definitions.hex_07.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeEstimate
import Definitions.hex_61.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVSmul
import Definitions.hex_b5.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorMulSelf
import Definitions.hex_3a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartImmersion
import Definitions.hex_3d.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagBundlePartialBlockMap
import Theorems.hex_c0.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_not_mem_mcPts_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
open GlobalTheory.CompanionTheory.Ar.Cmp.SncRes GlobalTheory.CompanionTheory.Ar.PB.WMan.Gen
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (z : (Σ k, ι k) → ℂ) :
    z ∉ mcPts (⊤ : Ideal (MRing ι)) := by
  first
  | exact (GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.not_mem_mcPts_top z)
  | (intros; exact (GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.not_mem_mcPts_top z))
  | (apply GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.not_mem_mcPts_top <;> first | assumption | infer_instance)
