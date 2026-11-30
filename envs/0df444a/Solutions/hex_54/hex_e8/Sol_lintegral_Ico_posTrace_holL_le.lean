-- Prove2me | solution 1 for lintegral_Ico_posTrace_holL_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:55.458336+00:00
-- url     : https://prove2.me/submissions/15a9430f-b39e-426a-888c-baa20f3a6659

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_30.hex_46.Thm_lintegral_posTrace_holL


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric
theorem _root_.solution {G : ℂ → ℂ} (k : ℝ)
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1)) :
    ∫⁻ r in Ico 0 1, posTrace (holL G k r) ≤
      ENNReal.ofReal (k ^ 2 / 2) * volume (G '' ball 0 1) := by
  have hU' : Ico (0 : ℝ) 1 = ⋃ n : ℕ, Icc 0 (1 - 1 / ((n : ℝ) + 2)) := by
    ext r
    simp only [mem_Ico, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩
      have hr : 0 < 1 - r := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - r))
      refine ⟨n, h0, ?_⟩
      have : 1 / ((n : ℝ) + 2) < 1 - r := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hr] at hn
        nlinarith
      linarith
    · rintro ⟨n, h0, h1⟩
      exact ⟨h0, by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                    linarith⟩
  rw [hU', setLIntegral_iUnion_of_directed]
  · refine iSup_le fun n => ?_
    have hb1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [lintegral_posTrace_holL k hG hinj hb1]
    gcongr
  · refine Monotone.directed_le fun i j hij => Icc_subset_Icc_right ?_
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
