-- Prove2me | solution 1 for tendsto_traceNorm_holL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:57.418653+00:00
-- url     : https://prove2.me/submissions/a7fccf4c-da99-481b-86e3-5e7f5cce9ef1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8a.hex_6e.Thm_traceNorm_holL_sub_le
public import Theorems.hex_13.hex_53.Thm_holVec_unif
public import Theorems.hex_88.hex_47.Thm_continuousOn_jac_uncurry
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac
public import Theorems.hex_df.hex_6f.Thm_uniform_in_snd


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun s => traceNorm (holL G k s - holL G k r)) (𝓝[Ico 0 1] r) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  set e := ε.toReal with hedef
  have hpi := Real.pi_pos
  obtain ⟨MJ, hMJ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (continuous_jac hG hr).continuousOn
  set K := |MJ| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  set C := k ^ 2 * π with hC
  have hC0 : 0 ≤ C := by positivity
  set δ₁ := e / (2 * (C + 1)) with hδ₁
  set δ₂ := e / (4 * (K + 1) * (C + 1)) with hδ₂
  have hδ₁pos : 0 < δ₁ := by positivity
  have hδ₂pos : 0 < δ₂ := by positivity
  set b := (1 + r) / 2 with hbdef
  have hb : b < 1 := by rw [hbdef]; linarith [hr.2]
  have hrb : r ∈ Icc 0 b := ⟨hr.1, by rw [hbdef]; linarith [hr.2]⟩
  have hbr : 0 < b - r := by rw [hbdef]; linarith [hr.2]
  obtain ⟨η₁, hη₁, h₁⟩ := uniform_in_snd ((continuousOn_jac_uncurry hG hb).mono
    (prod_mono_right (subset_univ (Icc 0 (2 * π))))) hrb hδ₁pos
  obtain ⟨η₂, hη₂, h₂⟩ := holVec_unif k hG hr hδ₂pos
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (ball_mem_nhds r (lt_min (lt_min hη₁ hη₂) hbr))] with s hs hsb
  rw [mem_ball, Real.dist_eq] at hsb
  have hs1 : |s - r| < η₁ := lt_of_lt_of_le hsb ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : |s - r| < η₂ := lt_of_lt_of_le hsb ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : |s - r| < b - r := lt_of_lt_of_le hsb (min_le_right _ _)
  have hsb' : s ∈ Icc 0 b := ⟨hs.1, by rw [abs_lt] at hs3; linarith [hs3.2]⟩
  refine (traceNorm_holL_sub_le k hG hr hs (δ₁ := δ₁) (δ₂ := δ₂) (K := K)
    (fun θ hθ => ?_) (h₂ s hs hs2) (fun θ hθ => ?_)).trans ?_
  · have := h₁ s hsb' hs1 θ hθ
    rw [Real.dist_eq] at this
    exact this.le
  · have := hMJ θ hθ
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  · rw [← ENNReal.ofReal_toReal hεt]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hedef]
    have e1 : 2 * K * δ₂ ≤ e / (2 * (C + 1)) := by
      rw [hδ₂, show 2 * K * (e / (4 * (K + 1) * (C + 1))) =
        e / (2 * (C + 1)) * (K / (K + 1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    calc k ^ 2 / 2 * (2 * π) * (δ₁ + 2 * K * δ₂) = C * (δ₁ + 2 * K * δ₂) := by rw [hC]; ring
      _ ≤ C * (e / (2 * (C + 1)) + e / (2 * (C + 1))) := by gcongr
      _ = e * (C / (C + 1)) := by field_simp; ring
      _ ≤ e := mul_le_of_le_one_right he.le ((div_le_one (by positivity)).2 (by linarith))
