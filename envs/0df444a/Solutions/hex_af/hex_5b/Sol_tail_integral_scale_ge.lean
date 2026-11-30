-- Prove2me | solution 1 for tail_integral_scale_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:17.659387+00:00
-- url     : https://prove2.me/submissions/8a15938a-592d-4289-be5c-2449f7ca3829

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_2e.hex_b6.Thm_holL_scale
public import Theorems.hex_4d.hex_99.Thm_spectralTail_holL_ge
public import Theorems.hex_9e.hex_84.Thm_spectralTail_smul


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hk : 0 < k) (m : ℕ) :
    ∃ c > 0, ∃ η > 0, ∀ s : ℝ, 3 / 4 ≤ s → s ≤ 1 → ∀ k' : ℝ, |k' - k| < η →
      ENNReal.ofReal c ≤ ∫⁻ r in Ico 0 1, spectralTail m (holL (fun z => G ((s : ℂ) * z)) k' r) := by
  obtain ⟨c, hc, η, hη, h⟩ := spectralTail_holL_ge k hG hinj hk m
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  set η' := min η (1 / 8) with hη'
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'8 : η' ≤ 1 / 8 := min_le_right _ _
  refine ⟨3 / 4 * c * (2 * η'), by positivity, η, hη, fun s hs34 hs1 k' hk' => ?_⟩
  have hs0 : 0 < s := by linarith
  set J := Ioo ((1 / 2 - η') / s) ((1 / 2 + η') / s) with hJ
  have hJsub : J ⊆ Ico (0 : ℝ) 1 := by
    intro r hr
    have h1 : 0 < (1 / 2 - η') / s := div_pos (by linarith) hs0
    have h2 : (1 / 2 + η') / s < 1 := by rw [div_lt_one hs0]; linarith
    exact ⟨(h1.trans hr.1).le, hr.2.trans h2⟩
  have hbd : ∀ r ∈ J, ENNReal.ofReal (3 / 4 * c) ≤
      spectralTail m (holL (fun z => G ((s : ℂ) * z)) k' r) := by
    intro r hr
    have hr' := hJsub hr
    have h1 : 1 / 2 - η' < s * r := by
      have := hr.1; rwa [div_lt_iff₀ hs0, mul_comm] at this
    have h2 : s * r < 1 / 2 + η' := by
      have := hr.2; rwa [lt_div_iff₀ hs0, mul_comm] at this
    have hsr : s * r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsr' : |s * r - 1 / 2| < η := by rw [abs_lt]; constructor <;> linarith
    rw [holL_scale k' hG hs0.le hs1 hr', spectralTail_smul m s hs0.le,
      ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hs34) (h (s * r) hsr hsr' k' hk')
  have hvol : ENNReal.ofReal (2 * η') ≤ volume J := by
    rw [hJ, Real.volume_Ioo]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_div, div_eq_mul_inv]
    have : 1 ≤ s⁻¹ := one_le_inv₀ hs0 |>.2 hs1
    nlinarith
  calc ENNReal.ofReal (3 / 4 * c * (2 * η'))
      = ENNReal.ofReal (3 / 4 * c) * ENNReal.ofReal (2 * η') :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (3 / 4 * c) * volume J := mul_le_mul_right hvol _
    _ = ∫⁻ _ in J, ENNReal.ofReal (3 / 4 * c) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ r in J, spectralTail m (holL (fun z => G ((s : ℂ) * z)) k' r) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hbd))
    _ ≤ _ := lintegral_mono_set hJsub
