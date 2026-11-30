-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_pullback_95f0e4378312
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:57.473708+00:00
-- url     : https://prove2.me/submissions/5836f7e7-2966-4d93-a5d9-868b0f113f86

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
theorem _root_.solution (A : FinHolAtlas e X) (B : FinHolAtlas e' Y) (h : Y → X)
    (hh : HoloMap B A h) (V : Set X) (P : LocPot X) (hP : IsPotential A P)
    (hnn : FormNonneg A V P) : FormNonneg B (h ⁻¹' V) (P.pullback h hh.1) := by
  intro x k y hy w
  obtain ⟨hyt, hyV, hyU⟩ := hy
  obtain ⟨j, hj⟩ := A.cover (h ((B.chart k).symm y))
  have hτa : AnalyticAt ℂ (A.chart j ∘ h ∘ (B.chart k).symm) y := hh.2 k j y ⟨hyt, hj⟩
  have hτy : (A.chart j ∘ h ∘ (B.chart k).symm) y ∈ (A.chart j).target :=
    (A.chart j).map_source hj
  have hsymm : (A.chart j).symm ((A.chart j ∘ h ∘ (B.chart k).symm) y) = h ((B.chart k).symm y) :=
    (A.chart j).left_inv hj
  have hev : (P.pullback h hh.1).φ x ∘ (B.chart k).symm =ᶠ[𝓝 y]
      (P.φ (h x) ∘ (A.chart j).symm) ∘ (A.chart j ∘ h ∘ (B.chart k).symm) := by
    have hc : ContinuousAt (h ∘ (B.chart k).symm) y :=
      hh.1.continuousAt.comp ((B.chart k).continuousAt_symm hyt)
    filter_upwards [hc.preimage_mem_nhds ((A.chart j).open_source.mem_nhds hj)] with y' hy'
    simp only [Function.comp_apply, LocPot.pullback]
    rw [(A.chart j).left_inv (show h ((B.chart k).symm y') ∈ (A.chart j).source from hy')]
  have hU : (A.chart j).symm ((A.chart j ∘ h ∘ (B.chart k).symm) y) ∈ P.U (h x) := by
    rw [hsymm]
    exact hyU
  rw [ReciprocityTheory.AnForm.levi_congr hev w, ReciprocityTheory.AnForm.levi_comp w hτa
    (ReciprocityTheory.AnForm.M.pot_contDiffAt_two hP (h x) j hτy hU)]
  refine hnn (h x) j _ ⟨hτy, ?_, hU⟩ _
  show (A.chart j).symm ((A.chart j ∘ h ∘ (B.chart k).symm) y) ∈ V
  rw [hsymm]
  exact hyV
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
