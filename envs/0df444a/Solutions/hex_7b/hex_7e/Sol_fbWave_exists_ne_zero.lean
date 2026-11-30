-- Prove2me | solution 1 for fbWave_exists_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:07.668699+00:00
-- url     : https://prove2.me/submissions/ecc3f482-c786-47ae-a822-ff0f3146cf51

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_54.hex_61.Thm_fbWave_polar
public import Theorems.hex_f5.hex_81.Thm_continuous_fbWave
public import Theorems.hex_21.hex_84.Thm_fbWave_zero_zero
public import Theorems.hex_35.hex_73.Thm_fbWave_zero_on_of_zero_on

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : k ≠ 0) (n : ℤ) {R : ℝ} (hR : 0 < R) :
    ∃ ρ ∈ Ioo 0 R, fbWave k n ρ ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hV : IsOpen (ball (0 : ℂ) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hzero : ∀ z ∈ ball (0 : ℂ) R \ {0}, fbWave k n z = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have hzR : ‖z‖ < R := by simpa using hz.1
    rw [← Complex.norm_mul_exp_arg_mul_I z, fbWave_polar,
      hcon ‖z‖ ⟨norm_pos_iff.2 hz0, hzR⟩, mul_zero]
  have h0 := fbWave_zero_on_of_zero_on hk hV _ n rfl hzero
  have hlim : Tendsto (fbWave k 0) (𝓝[≠] 0) (𝓝 (fbWave k 0 0)) :=
    (continuous_fbWave k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : fbWave k 0 =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (ball_mem_nhds (0 : ℂ) hR)] with z hz
    exact h0 z ⟨hz.2, hz.1⟩
  have : fbWave k 0 0 = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  rw [fbWave_zero_zero] at this
  exact one_ne_zero this
