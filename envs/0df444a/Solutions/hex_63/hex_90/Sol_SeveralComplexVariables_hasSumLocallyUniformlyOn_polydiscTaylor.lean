-- Prove2me | solution 1 for SeveralComplexVariables.hasSumLocallyUniformlyOn_polydiscTaylor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:29:45.618861+00:00
-- url     : https://prove2.me/submissions/1e4d1929-5b3c-4b6b-b39c-8d25aec3ba91

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_c5.hex_33.Thm_SeveralComplexVariables_hasSumUniformlyOn_polydiscTaylor
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_8f.hex_02.Thm_SeveralComplexVariables_isOpen_polydiscWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.count_multiIndexList
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E} {c : Fin d → ℂ}
    {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) :
    HasSumLocallyUniformlyOn
      (fun (m : Fin d → ℕ) h => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m)
      (fun h => f (c + h)) (polydiscWithRadii 0 R) := by
  apply hasSumLocallyUniformlyOn_of_of_forall_exists_nhds
  intro h hh
  let s (i : Fin d) := (‖h i‖ + R i) / 2
  have hhR (i) : ‖h i‖ < R i := by simpa using mem_polydiscWithRadii.mp hh i
  have hs (i) : 0 ≤ s i := by dsimp [s]; linarith [norm_nonneg (h i), hR i]
  have hsR (i) : s i < R i := by dsimp [s]; linarith [hhR i]
  have hhs : h ∈ polydiscWithRadii 0 s := mem_polydiscWithRadii.mpr (by
    intro i; simp only [Pi.zero_apply, dist_zero_right]; dsimp [s]; linarith [hhR i])
  refine ⟨closedPolydiscWithRadii 0 s, ?_,
    hasSumUniformlyOn_polydiscTaylor hR hs hsR hfc hfa hM⟩
  apply mem_nhdsWithin_of_mem_nhds
  exact Filter.mem_of_superset ((isOpen_polydiscWithRadii 0 s).mem_nhds hhs)
    (fun z hz => mem_closedPolydiscWithRadii.mpr (fun i =>
      (mem_polydiscWithRadii.mp hz i).le))
end SeveralComplexVariables
