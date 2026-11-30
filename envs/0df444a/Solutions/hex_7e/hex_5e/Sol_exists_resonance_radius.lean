-- Prove2me | solution 1 for exists_resonance_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:27.482064+00:00
-- url     : https://prove2.me/submissions/f29ca890-6174-4b64-b7d7-bdc1dd6cb19c

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_d8.hex_4e.Thm_tendsto_dirichletEigenvalue_image_ball
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_01.hex_94.Thm_dirichletEigenvalue_image_ball_continuousOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hlam : dirichletEigenvalue (F '' ball 0 1) j ≤ ENNReal.ofReal (k ^ 2)) :
    ∃ r ∈ Ioc (0 : ℝ) 1, dirichletEigenvalue (F '' ball 0 r) j = ENNReal.ofReal (k ^ 2) := by
  have h0U : (0 : ℂ) ∈ U := hDU (mem_closedBall_self zero_le_one)
  have hF0 : DifferentiableAt ℂ F 0 := hF.differentiableAt (hU.mem_nhds h0U)
  have ht := tendsto_dirichletEigenvalue_image_ball hF0 hj
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (k ^ 2) < dirichletEigenvalue (F '' ball 0 r) j ∧ r < 1 :=
    (ht.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)).and
      (nhdsWithin_le_nhds (eventually_lt_nhds one_pos))
  obtain ⟨r₀, ⟨hr₀v, hr₀1⟩, hr₀0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hcont : ContinuousOn (fun r : ℝ => dirichletEigenvalue (F '' ball 0 r) j) (Icc r₀ 1) :=
    (dirichletEigenvalue_image_ball_continuousOn F U hU hDU hF hinj j).mono
      (Icc_subset_Ioc_iff hr₀1.le |>.2 ⟨hr₀0, le_rfl⟩)
  obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc' hr₀1.le hcont ⟨hlam, hr₀v.le⟩
  exact ⟨r, ⟨lt_of_lt_of_le (show (0 : ℝ) < r₀ from hr₀0) hr.1, hr.2⟩, hrv⟩
