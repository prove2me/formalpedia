-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.local_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:35:09.686588+00:00
-- url     : https://prove2.me/submissions/b82de18e-d1cc-4808-8c12-fdff226fa16b

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_24.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_holoOn_continuousOn
import Theorems.hex_8f.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_subset_closure_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} (A : FinHolAtlas e X) {ψ φ : OpenPartialHomeomorph X (Fin e → ℂ)}
    {i : Fin e} {a u u₂ h P : X → ℂ}
    (ha : ContinuousOn a (ψ.source ∩ φ.source))
    (hu : A.HoloOn ψ.source u) (hu0 : ∀ y ∈ ψ.source, u y ≠ 0)
    (hu₂ : A.HoloOn φ.source u₂) (hu₂0 : ∀ y ∈ φ.source, u₂ y ≠ 0)
    (hh : A.HoloOn (ψ.source ∩ φ.source) h) (hh0 : ∀ y ∈ ψ.source ∩ φ.source, h y ≠ 0)
    (hP : ContinuousOn P ψ.source)
    (he : ∀ y ∈ ψ.source ∩ φ.source, a y * (u₂ y * (h y * ψ y i)) = u y * (P y * ψ y i)) :
    ∃ t : X → ℂ, A.HoloOn (ψ.source ∩ φ.source) t ∧ (∀ y ∈ ψ.source ∩ φ.source, t y ≠ 0) ∧
      ∀ y ∈ ψ.source ∩ φ.source, a y = t y * P y := by
  have hSo : IsOpen (ψ.source ∩ φ.source) := ψ.open_source.inter φ.open_source
  have hu' : A.HoloOn (ψ.source ∩ φ.source) u := fun j => (hu j).mono fun z hz => ⟨hz.1, hz.2.1⟩
  have hu₂' : A.HoloOn (ψ.source ∩ φ.source) u₂ :=
    fun j => (hu₂ j).mono fun z hz => ⟨hz.1, hz.2.2⟩
  have hc1 := holoOn_continuousOn A hu' hSo
  have hc2 := holoOn_continuousOn A hu₂' hSo
  have hc3 := holoOn_continuousOn A hh hSo
  have key : EqOn (fun y => a y * (u₂ y * h y)) (fun y => u y * P y) (ψ.source ∩ φ.source) := by
    refine Set.EqOn.of_subset_closure (s := {y ∈ ψ.source ∩ φ.source | ψ y i ≠ 0}) ?_
      (ha.mul (hc2.mul hc3)) (hc1.mul (hP.mono inter_subset_left))
      (fun y hy => hy.1) (subset_closure_ne ψ i hSo inter_subset_left)
    rintro y ⟨hy, hne⟩
    have := he y hy
    refine mul_right_cancel₀ hne ?_
    calc a y * (u₂ y * h y) * ψ y i = a y * (u₂ y * (h y * ψ y i)) := by ring
      _ = u y * (P y * ψ y i) := this
      _ = u y * P y * ψ y i := by ring
  refine ⟨fun y => u y / (u₂ y * h y), fun j z hz => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hy : (A.chart j).symm z ∈ ψ.source ∩ φ.source := hz.2
    exact (hu' j z hz).div ((hu₂' j z hz).mul (hh j z hz))
      (mul_ne_zero (hu₂0 _ hy.2) (hh0 _ hy))
  · exact div_ne_zero (hu0 _ hy.1) (mul_ne_zero (hu₂0 _ hy.2) (hh0 _ hy))
  · have h1 : u₂ y * h y ≠ 0 := mul_ne_zero (hu₂0 _ hy.2) (hh0 _ hy)
    have h2 := key hy
    show a y = u y / (u₂ y * h y) * P y
    rw [div_mul_eq_mul_div, eq_div_iff h1]
    exact h2
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
