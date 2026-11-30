-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_chart_on_96402480b6f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:27.665458+00:00
-- url     : https://prove2.me/submissions/fec78182-2d40-487c-b745-197937293ae7

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Theorems.hex_07.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_potForm_contDiffAt_0cea821284b5
import Theorems.hex_b9.hex_9e.Thm_ReciprocityTheory_AnForm_A_maDens_comp
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_AnForm_M_hessCGerm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_AnForm_M_maDens_congr_hessC
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X}
  {th : LocPot X} {u : Fin D → X → ℝ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (j k : Fin A.n) {y : Fin D → ℂ} (hy : y ∈ (A.chart j).target)
    (hyk : (A.chart j).symm y ∈ (A.chart k).source) (hyYo : (A.chart j).symm y ∈ Yo) :
    locDens A (fun i => potForm th (u i)) j y =
      locDens A (fun i => potForm th (u i)) k (A.chart k ((A.chart j).symm y)) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC (A.chart k ∘ (A.chart j).symm) y).det := by
  set Φ : Fin D → LocPot X := fun i => potForm th (u i) with hΦ
  have hτ : AnalyticAt ℂ (A.chart k ∘ (A.chart j).symm) y := A.holo j k y ⟨hy, hyk⟩
  have hsk : (A.chart k).symm (A.chart k ((A.chart j).symm y)) = (A.chart j).symm y :=
    (A.chart k).left_inv hyk
  have htk : A.chart k ((A.chart j).symm y) ∈ (A.chart k).target := (A.chart k).map_source hyk
  have hL : locDens A Φ k (A.chart k ((A.chart j).symm y)) =
      ReciprocityTheory.AnForm.maDens (fun i y' => (Φ i).φ ((A.chart j).symm y) ((A.chart k).symm y'))
        (A.chart k ((A.chart j).symm y)) := by
    simp only [locDens, hsk]
  have hsm : ∀ i, ContDiffAt ℝ 2 (fun y' => (Φ i).φ ((A.chart j).symm y) ((A.chart k).symm y'))
      ((A.chart k ∘ (A.chart j).symm) y) := fun i =>
    potForm_contDiffAt hYo hth hu i _ k htk
      (show (A.chart k).symm (A.chart k ((A.chart j).symm y)) ∈ Yo by rw [hsk]; exact hyYo)
      (show (A.chart k).symm (A.chart k ((A.chart j).symm y)) ∈ th.U ((A.chart j).symm y) by
        rw [hsk]; exact th.mem_U _)
  have hcomp := ReciprocityTheory.AnForm.A.maDens_comp
    (fun i y' => (Φ i).φ ((A.chart j).symm y) ((A.chart k).symm y'))
    (A.chart k ∘ (A.chart j).symm) y hτ hsm
  have key : locDens A Φ j y = ReciprocityTheory.AnForm.maDens (fun i =>
      (fun y' => (Φ i).φ ((A.chart j).symm y) ((A.chart k).symm y')) ∘
        (A.chart k ∘ (A.chart j).symm)) y := by
    unfold locDens
    apply ReciprocityTheory.AnForm.M.maDens_congr_hessC
    intro i
    apply ReciprocityTheory.AnForm.M.hessCGerm
    have hWo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart k).source) :=
      (A.chart j).isOpen_inter_preimage_symm (A.chart k).open_source
    filter_upwards [hWo.mem_nhds (show y ∈ (A.chart j).target ∩
      (A.chart j).symm ⁻¹' (A.chart k).source from ⟨hy, hyk⟩)] with w hw
    simp only [Function.comp_apply]
    rw [(A.chart k).left_inv hw.2]
  rw [hL, key]
  exact hcomp
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
