-- Prove2me | solution 1 for countable_crossing_times_holU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:26.181131+00:00
-- url     : https://prove2.me/submissions/69e77d7f-e525-4f17-9b99-9b17579c25c4

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_03.hex_de.Thm_finite_crossing_times
public import Theorems.hex_80.hex_8b.Thm_holonomy_path


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {F : ℂ → ℂ} (hG : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn F (ball 0 1)) {k : ℝ} (hk : 0 < k) {α : ℝ} (hα0 : 0 < α)
    (hα : α < 2 * Real.pi) :
    {t ∈ Ioo 0 1 | ∃ x : L2N, x ≠ 0 ∧ holU F k t x = exp (α * I) • x}.Countable := by
  have hsub : {t ∈ Ioo 0 1 | ∃ x : L2N, x ≠ 0 ∧ holU F k t x = exp (α * I) • x} ⊆
      ⋃ n : ℕ, {t ∈ Ioo 0 (1 - 1 / ((n : ℝ) + 2)) |
        ∃ x : L2N, x ≠ 0 ∧ holU F k t x = exp (α * I) • x} := by
    rintro t ⟨⟨h0, h1⟩, hx⟩
    have hr : 0 < 1 - t := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - t))
    refine mem_iUnion.2 ⟨n, ⟨h0, ?_⟩, hx⟩
    have : 1 / ((n : ℝ) + 2) < 1 - t := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hr] at hn
      nlinarith
    linarith
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n => ?_)
  have hb0 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      gcongr; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  have hb1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  exact (finite_crossing_times (holonomy_path k hG hinj hk hb0 hb1).1 hα0 hα).countable
