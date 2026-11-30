-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.slice_posPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:08.242643+00:00
-- url     : https://prove2.me/submissions/13a4b071-b23a-4c50-9b58-60946d5e2872

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_6a.hex_7e.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_analyticAt_removeNth_comp
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} (A : FinHolAtlas (e + 1) X) (S : Set X) (B : FinHolAtlas e S)
    (hB : HoloMap B A Subtype.val)
    (hch : ∀ j, ∃ (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (i : Fin (e + 1))
        (hS : ∀ y ∈ ψ.source, y ∈ S ↔ ψ y i = 0) (w : S),
        IsCompatChart A ψ ∧ B.chart j = sliceChart ψ i S hS w)
    (Θ : LocPot X) (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ) :
    IsPosPot B (Θ.pullback Subtype.val hB.1) := by
  intro x j y hy w hw
  obtain ⟨ψ, i, hS, w0, hc, hj⟩ := hch j
  obtain ⟨hyt, hyU⟩ := hy
  have hyU' : ((B.chart j).symm y).1 ∈ Θ.U x.1 := hyU
  obtain ⟨k, hk⟩ := A.cover ((B.chart j).symm y).1
  have hτ : AnalyticAt ℂ (A.chart k ∘ Subtype.val ∘ (B.chart j).symm) y := hB.2 j k y ⟨hyt, hk⟩
  have hcont : ContinuousAt (Subtype.val ∘ (B.chart j).symm) y :=
    continuous_subtype_val.continuousAt.comp ((B.chart j).continuousAt_symm hyt)
  have hnear : ∀ᶠ z in 𝓝 y, ((B.chart j).symm z).1 ∈ (A.chart k).source :=
    hcont.preimage_mem_nhds ((A.chart k).open_source.mem_nhds hk)
  have hτmem : (A.chart k ∘ Subtype.val ∘ (B.chart j).symm) y ∈
      (A.chart k).target ∩ (A.chart k).symm ⁻¹' Θ.U x.1 :=
    ⟨(A.chart k).map_source hk, by
      show (A.chart k).symm (A.chart k ((B.chart j).symm y).1) ∈ Θ.U x.1
      rw [(A.chart k).left_inv hk]; exact hyU'⟩
  have hF : ContDiffAt ℝ 2 (Θ.φ x.1 ∘ (A.chart k).symm)
      ((A.chart k ∘ Subtype.val ∘ (B.chart j).symm) y) :=
    ((hΘ.1 x.1 k).contDiffAt (((A.chart k).isOpen_inter_preimage_symm
      (Θ.isOpen_U x.1)).mem_nhds hτmem)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hgerm : ((Θ.pullback Subtype.val hB.1).φ x) ∘ (B.chart j).symm =ᶠ[𝓝 y]
      (Θ.φ x.1 ∘ (A.chart k).symm) ∘ (A.chart k ∘ Subtype.val ∘ (B.chart j).symm) := by
    filter_upwards [hnear] with z hz
    show Θ.φ x.1 ((B.chart j).symm z).1 =
      Θ.φ x.1 ((A.chart k).symm (A.chart k ((B.chart j).symm z).1))
    rw [(A.chart k).left_inv hz]
  rw [levi_congr hgerm w, levi_comp w hτ hF]
  refine hpos x.1 k _ hτmem _ ?_

  have hchart : ∀ p : S, B.chart j p = i.removeNth (ψ p.1) := fun p => by rw [hj]; rfl
  have hsrc : ∀ p : S, p ∈ (B.chart j).source → p.1 ∈ ψ.source := fun p hp => by
    rw [hj] at hp; exact hp
  have hqψ : ((B.chart j).symm y).1 ∈ ψ.source := hsrc _ ((B.chart j).map_target hyt)
  have hR : AnalyticAt ℂ (fun v => i.removeNth ((ψ ∘ (A.chart k).symm) v))
      ((A.chart k ∘ Subtype.val ∘ (B.chart j).symm) y) :=
    analyticAt_removeNth_comp i ((hc k).1 _ ⟨hτmem.1, by
      show (A.chart k).symm (A.chart k ((B.chart j).symm y).1) ∈ ψ.source
      rw [(A.chart k).left_inv hk]; exact hqψ⟩)
  have hev : (fun v => i.removeNth ((ψ ∘ (A.chart k).symm) v)) ∘
      (A.chart k ∘ Subtype.val ∘ (B.chart j).symm) =ᶠ[𝓝 y] id := by
    filter_upwards [hnear, (B.chart j).open_target.mem_nhds hyt] with z hz hzt
    show i.removeNth (ψ ((A.chart k).symm (A.chart k ((B.chart j).symm z).1))) = z
    rw [(A.chart k).left_inv hz, ← hchart, (B.chart j).right_inv hzt]
  have hcomp := fderiv_comp y hR.differentiableAt hτ.differentiableAt
  rw [hev.fderiv_eq, fderiv_id] at hcomp
  intro h0
  apply hw
  have := congrArg (fun T => T w) hcomp
  simpa [h0] using this
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
