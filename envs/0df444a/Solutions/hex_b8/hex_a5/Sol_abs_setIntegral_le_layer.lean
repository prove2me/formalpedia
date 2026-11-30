-- Prove2me | solution 1 for abs_setIntegral_le_layer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:56.103055+00:00
-- url     : https://prove2.me/submissions/494747de-08c7-44e7-89cc-5cbb228d179a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_fa.hex_c4.Thm_measurableSet_annLayer
public import Theorems.hex_1c.hex_09.Thm_volume_real_annLayer_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {g : ℂ → ℝ} {K t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hK : 0 ≤ K) (hgi : IntegrableOn g (ball 0 1)) (hg : ∀ z ∈ ball (0 : ℂ) 1, |g z| ≤ K)
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, z ∉ annLayer t → g z = 0) :
    |∫ z in ball (0 : ℂ) 1, g z| ≤ K * (2 * π * t) := by
  have hind : IntegrableOn ((annLayer t).indicator fun _ => K) (ball (0 : ℂ) 1) :=
    (integrableOn_const measure_ball_lt_top.ne).indicator (measurableSet_annLayer t)
  calc |∫ z in ball (0 : ℂ) 1, g z| ≤ ∫ z in ball (0 : ℂ) 1, |g z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z in ball (0 : ℂ) 1, (annLayer t).indicator (fun _ => K) z := by
        refine setIntegral_mono_on hgi.abs hind measurableSet_ball fun z hz => ?_
        by_cases hzA : z ∈ annLayer t
        · rw [indicator_of_mem hzA]; exact hg z hz
        · rw [indicator_of_notMem hzA, hg0 z hz hzA, abs_zero]
    _ = K * volume.real (annLayer t ∩ ball 0 1) := by
        rw [integral_indicator_const _ (measurableSet_annLayer t), smul_eq_mul, mul_comm,
          measureReal_restrict_apply (measurableSet_annLayer t)]
    _ ≤ K * (2 * π * t) := by
        gcongr
        have hfin : volume (annLayer t) ≠ ⊤ := by
          have hsub : annLayer t ⊆ closedBall (0 : ℂ) 1 := fun z hz => by
            rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg z, hz.2]
          exact ne_top_of_le_ne_top
            (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1)).ne
            (measure_mono hsub)
        exact (measureReal_mono inter_subset_left hfin).trans (volume_real_annLayer_le ht ht2)
