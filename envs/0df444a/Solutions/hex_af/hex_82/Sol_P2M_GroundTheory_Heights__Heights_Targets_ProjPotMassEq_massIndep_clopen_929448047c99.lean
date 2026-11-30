-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_massIndep_clopen_929448047c99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:24.125525+00:00
-- url     : https://prove2.me/submissions/da0dd48d-3795-4dba-ae30-089bdbdacdae

import Mathlib
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_e1.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjRegular
import Definitions.hex_05.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjPotMassEq
import Definitions.hex_c0.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotMassEqGen
import Theorems.hex_0f.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_mInt_congr_6af1b6544da7
import Theorems.hex_96.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_locDens_congr_germ_937c8719d207
import Theorems.hex_07.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_eventually_symm_mem_f78896bd842e
import Theorems.hex_96.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_smooth_indicator_2f440d11df00
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_48.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mInt_congr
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open scoped ContDiff
open GroundTheory.Heights₂.Heights.Targets.ProjPotMassEq
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.Targets.ProjPotMassEq
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) {Φ : LocPot X}
    (hΦ : IsPotential A Φ) (Θ : LocPot X) (u : X → ℝ) (hu : A.Smooth u) {C : Set X}
    (hC : IsClopen C)
    (hΘ : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ C →
      locDens A (fun _ => Θ) j y = locDens A (fun _ => Φ + LocPot.ofFun u) j y) :
    mInt A (fun _ => Φ) (C.indicator fun _ => (1 : ℝ)) =
      mInt A (fun _ => Θ) (C.indicator fun _ => (1 : ℝ)) := by
  set w := C.indicator u with hw_def
  have hw : A.Smooth w := smooth_indicator A hC hu
  have hΦw : IsPotential A (Φ + LocPot.ofFun w) := isPotentialAdd A _ _ hΦ (isPotential_ofFun A w hw)
  have hg : Continuous (C.indicator fun _ : X => (1 : ℝ)) := hC.continuous_indicator continuous_const
  have hg' : Continuous (Cᶜ.indicator fun _ : X => (1 : ℝ)) :=
    hC.compl.continuous_indicator continuous_const
  have hsplit : (fun _ : X => (1 : ℝ)) = fun x =>
      1 * C.indicator (fun _ => (1 : ℝ)) x + Cᶜ.indicator (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [hx]
  have h1 := mIntLinear A (fun _ => Φ) (fun _ => hΦ) 1 _ _
    (mIntegrableCont A _ (fun _ => hΦ) _ hg) (mIntegrableCont A _ (fun _ => hΦ) _ hg')
  have h2 := mIntLinear A (fun _ => Φ + LocPot.ofFun w) (fun _ => hΦw) 1 _ _
    (mIntegrableCont A _ (fun _ => hΦw) _ hg) (mIntegrableCont A _ (fun _ => hΦw) _ hg')
  rw [← hsplit] at h1 h2
  have h3 : mInt A (fun _ => Φ + LocPot.ofFun w) (fun _ => 1) = mInt A (fun _ => Φ) (fun _ => 1) :=
    massIndep A (fun _ => Φ) (fun _ => w) (fun _ => hΦ) (fun _ => hw)
  have h4 : mInt A (fun _ => Φ + LocPot.ofFun w) (Cᶜ.indicator fun _ => (1 : ℝ)) =
      mInt A (fun _ => Φ) (Cᶜ.indicator fun _ => (1 : ℝ)) := by
    refine mInt_congr A _ _ _ fun j y hy hne => locDens_congr_germ A _ _ j y ?_
    have hyC : (A.chart j).symm y ∈ Cᶜ := by
      by_contra h
      exact hne (Set.indicator_of_notMem h _)
    filter_upwards [eventually_symm_mem A j hy hC.compl.isOpen hyC] with y' hy'
    show Φ.φ _ _ + w _ = Φ.φ _ _
    rw [hw_def, Set.indicator_of_notMem hy', add_zero]
  have h5 : mInt A (fun _ => Φ + LocPot.ofFun w) (C.indicator fun _ => (1 : ℝ)) =
      mInt A (fun _ => Θ) (C.indicator fun _ => (1 : ℝ)) := by
    refine mInt_congr A _ _ _ fun j y hy hne => ?_
    have hyC : (A.chart j).symm y ∈ C := by
      by_contra h
      exact hne (Set.indicator_of_notMem h _)
    rw [hΘ j y hy hyC]
    refine locDens_congr_germ A _ _ j y ?_
    filter_upwards [eventually_symm_mem A j hy hC.isOpen hyC] with y' hy'
    show Φ.φ _ _ + w _ = Φ.φ _ _ + u _
    rw [hw_def, Set.indicator_of_mem hy']
  linarith
end GroundTheory.Heights₂.Heights.Targets.ProjPotMassEq
