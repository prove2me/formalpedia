-- Prove2me | solution 1 for holonomy_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:29.672242+00:00
-- url     : https://prove2.me/submissions/ffc152a3-4132-4f0c-9dca-74b015d52bd4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_30.hex_46.Thm_lintegral_posTrace_holL
public import Theorems.hex_01.hex_d4.Thm_re_inner_holL_pos
public import Theorems.hex_ef.hex_00.Thm_generator_holU
public import Theorems.hex_93.hex_dc.Thm_contDiffOn_holU
public import Theorems.hex_b1.hex_95.Thm_tendsto_traceNorm_holL
public import Theorems.hex_8b.hex_43.Thm_holA_isPositive
public import Theorems.hex_1f.hex_64.Thm_holL_isPosTraceClass
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_f4.hex_33.Thm_holU_mem_unitary
public import Theorems.hex_b5.hex_c1.Thm_holU_zero
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball
public import Theorems.hex_39.hex_ee.Thm_spectralTail_holL_pos


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
theorem _root_.solution {F : ℂ → ℂ} (hG : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn F (ball 0 1)) (hk : 0 < k) {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) :
    IsAdmissiblePath b (holU F k) ∧
      (∀ r ∈ Icc 0 b, generator (holU F k) b r = holL F k r) ∧
      (∫⁻ r in Icc 0 b, posTrace (holL F k r)) =
        ENNReal.ofReal (k ^ 2 / 2) * volume (F '' ball 0 b) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ r ∈ Ioc 0 b, 0 < spectralTail m (holL F k r) := by
  have hsub : Icc 0 b ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right hb1
  have hgen : ∀ r ∈ Icc 0 b, generator (holU F k) b r = holL F k r := fun r hr =>
    generator_holU k hG hb0 hb1 hr (holA_isPositive k hG (hsub hr)).isSelfAdjoint
  refine ⟨⟨hb0, fun t ht => ?_, ?_, ?_, ?_, ?_, fun t ht v hv => ?_⟩, hgen,
    lintegral_posTrace_holL k hG hinj hb1, fun m _ r hr =>
    spectralTail_holL_pos k hG hinj hk m ⟨hr.1, hr.2.trans_lt hb1⟩⟩
  · exact (holU_mem_unitary k isOpen_ball hG seg_mem_ball (hsub ht)
      (circ_mem_ball (hsub ht))).2.2
  · exact (holU_zero k isOpen_ball hG seg_mem_ball).2.2
  · exact contDiffOn_holU k hG hb0 hb1
  · intro t ht
    rw [hgen t ht]
    exact holL_isPosTraceClass k hG (hsub ht)
  · intro t ht
    refine ((tendsto_traceNorm_holL k hG (hsub ht)).mono_left (nhdsWithin_mono _ hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hgen s hs, hgen t ht]
  · rw [hgen t (Ioc_subset_Icc_self ht)]
    exact re_inner_holL_pos k hG hinj hk ⟨ht.1, ht.2.trans_lt hb1⟩ hv
