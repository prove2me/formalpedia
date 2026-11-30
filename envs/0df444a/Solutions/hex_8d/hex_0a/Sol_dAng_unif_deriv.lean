-- Prove2me | solution 1 for dAng_unif_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:17.14267+00:00
-- url     : https://prove2.me/submissions/cd57a8fa-abf0-4a48-bcf4-725d8c3c84cc

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_fb.hex_33.Thm_hasDerivAt_dAng
public import Theorems.hex_70.hex_2c.Thm_continuousOn_dMix_uncurry
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_df.hex_6f.Thm_uniform_in_snd


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r| < δ → ∀ θ ∈ Icc 0 (2 * π),
      ‖dAng G s θ - dAng G r θ - (s - r) * dMix G r θ‖ ≤ ε * |s - r| := by
  set b := (1 + r) / 2 with hbdef
  have hb : b < 1 := by rw [hbdef]; linarith [hr.2]
  have hrb : r ∈ Icc 0 b := ⟨hr.1, by rw [hbdef]; linarith [hr.2]⟩
  obtain ⟨η, hη, h⟩ := uniform_in_snd ((continuousOn_dMix_uncurry hG hb).mono
    (prod_mono_right (subset_univ (Icc 0 (2 * π))))) hrb hε
  have hbr : 0 < b - r := by rw [hbdef]; linarith [hr.2]
  refine ⟨min η (b - r), lt_min hη hbr, fun s hs hsr θ hθ => ?_⟩
  have hsr1 := lt_of_lt_of_le hsr (min_le_left _ _)
  have hsr2 := lt_of_lt_of_le hsr (min_le_right _ _)
  set S := Icc 0 b ∩ Ioo (r - η) (r + η) with hS
  have hSc : Convex ℝ S := (convex_Icc _ _).inter (convex_Ioo _ _)
  have hrS : r ∈ S := ⟨hrb, by constructor <;> linarith⟩
  have hsS : s ∈ S := by
    rw [abs_lt] at hsr1 hsr2
    exact ⟨⟨hs.1, by linarith⟩, by constructor <;> linarith⟩
  have hderiv : ∀ u ∈ S, HasDerivWithinAt (fun u => dAng G u θ - u * dMix G r θ)
      (dMix G u θ - dMix G r θ) S u := by
    intro u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.1, lt_of_le_of_lt hu.1.2 hb⟩
    have h1 := hasDerivAt_dAng hG hu' θ
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * dMix G r θ) (dMix G r θ) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (dMix G r θ)
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ u ∈ S, ‖dMix G u θ - dMix G r θ‖ ≤ ε := by
    intro u hu
    have := h u hu.1 (abs_lt.2 ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩) θ hθ
    rw [dist_eq_norm] at this
    exact this.le
  have hle := hSc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hrS hsS
  rw [Real.norm_eq_abs] at hle
  have heq : dAng G s θ - dAng G r θ - (s - r) * dMix G r θ =
      (dAng G s θ - s * dMix G r θ) - (dAng G r θ - r * dMix G r θ) := by
    push_cast; ring
  rwa [heq]
