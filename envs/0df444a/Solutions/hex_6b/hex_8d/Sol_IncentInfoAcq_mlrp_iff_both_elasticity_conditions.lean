-- Prove2me | solution 1 for IncentInfoAcq.mlrp_iff_both_elasticity_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:49:25.992138+00:00
-- url     : https://prove2.me/submissions/ebe8706f-822c-4524-b1b1-e246c1e7bd57

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
import Theorems.hex_b9.hex_0a.Thm_IncentInfoAcq_lemma_1

open Set Filter Topology

namespace IncentInfoAcq

lemma M1_phi_zero_ne {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : ϕ 0 ≠ 0 := by
  intro h
  have hz : ϕ = fun _ => 0 := by
    funext x
    have hle : ϕ x ≤ ϕ 0 := by
      rcases le_total 0 x with hx | hx
      · exact hϕ.2.2.2.2.2 (le_refl (0:ℝ)) hx hx
      · rw [← hϕ.2.2.2.2.1 x]
        exact hϕ.2.2.2.2.2 (le_refl (0:ℝ)) (show (0:ℝ) ≤ -x by linarith) (show (0:ℝ) ≤ -x by linarith)
    linarith [hϕ.2.1 x]
  have h1 := hϕ.2.2.2.1
  rw [hz] at h1
  simp at h1

lemma M1_deriv_nonpos {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ} (ht : 0 < t) :
    deriv ϕ t ≤ 0 := by
  have hg : Antitone (fun y => ϕ (max y (t / 2))) := by
    intro y z hyz
    have h1 : (0:ℝ) ≤ max y (t / 2) := le_trans (by linarith) (le_max_right _ _)
    have h2 : (0:ℝ) ≤ max z (t / 2) := le_trans (by linarith) (le_max_right _ _)
    exact hϕ.2.2.2.2.2 h1 h2 (max_le_max hyz le_rfl)
  have heq : (fun y => ϕ (max y (t / 2))) =ᶠ[𝓝 t] ϕ := by
    filter_upwards [lt_mem_nhds (show t / 2 < t by linarith)] with y hy
    rw [max_eq_left hy.le]
  rw [← heq.deriv_eq]
  exact hg.deriv_nonpos

lemma M1_eta_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : eta ϕ 0 = 0 := by
  unfold eta
  rw [if_neg (M1_phi_zero_ne hϕ)]
  simp [etaReal]

lemma M1_eta_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ eta ϕ t := by
  unfold eta
  split_ifs with h
  · exact le_top
  · rw [EReal.coe_nonneg]
    unfold etaReal
    apply div_nonneg _ (hϕ.2.1 t)
    rcases eq_or_lt_of_le ht with h0 | h0
    · rw [← h0]; simp
    · have := M1_deriv_nonpos hϕ h0
      nlinarith

end IncentInfoAcq

open IncentInfoAcq in
theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (IncreasingElasticityAbove ϕ 1 ∧ IncreasingElasticityBelow ϕ ↔ MonotoneOn (eta ϕ) (Set.Ioi 0)) ∧
    (MonotoneOn (eta ϕ) (Set.Ioi 0) ↔
      ∀ x1 x2 : ℝ, 0 ≤ x1 → x1 ≤ x2 →
        MonotoneOn (fun lam => sigDens ϕ x1 0 lam / sigDens ϕ x2 0 lam)
          {lam | 0 < lam ∧ 0 < ϕ (lam * x2)}) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hA, hB⟩ x hx y hy hxy
    unfold IncreasingElasticityAbove at hA
    unfold IncreasingElasticityBelow at hB
    have h1 := hA hx hy hxy
    have h2 := hB hx hy hxy
    simp only [EReal.coe_one] at h1
    dsimp only at h1 h2
    rcases le_total (eta ϕ x) 1 with h | h
    · calc eta ϕ x = min (eta ϕ x) 1 := (min_eq_left h).symm
        _ ≤ min (eta ϕ y) 1 := h2
        _ ≤ eta ϕ y := min_le_left _ _
    · have hy1 : (1 : EReal) ≤ eta ϕ y := by
        have h3 := h2
        rw [min_eq_right h] at h3
        exact (le_min_iff.1 h3).1
      calc eta ϕ x = max (eta ϕ x) 1 := (max_eq_left h).symm
        _ ≤ max (eta ϕ y) 1 := h1
        _ = eta ϕ y := max_eq_left hy1
  · intro hm
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      exact max_le_max (hm hx hy hxy) le_rfl
    · intro x hx y hy hxy
      exact min_le_min (hm hx hy hxy) le_rfl
  · intro hmono x1 x2 hx1 hx12 l1 hl1 l2 hl2 hl
    obtain ⟨hl1p, -⟩ := hl1
    obtain ⟨hl2p, hl2ϕ⟩ := hl2
    have hx2 : 0 ≤ x2 := hx1.trans hx12
    rcases eq_or_lt_of_le hl with h | h
    · rw [h]
    · have hpos : ∀ μ ∈ Icc l1 l2, 0 < ϕ (μ * x2) := fun μ hμ =>
        lt_of_lt_of_le hl2ϕ (hϕ.2.2.2.2.2 (mul_nonneg (by linarith [hμ.1]) hx2)
          (mul_nonneg hl2p.le hx2) (mul_le_mul_of_nonneg_right hμ.2 hx2))
      have hcomp : ∀ μ ∈ Icc l1 l2, eta ϕ (μ * x1) ≤ eta ϕ (μ * x2) := by
        intro μ hμ
        have hμp : 0 < μ := by linarith [hμ.1]
        rcases eq_or_lt_of_le hx1 with h0 | h0
        · rw [← h0, mul_zero, M1_eta_zero hϕ]
          exact M1_eta_nonneg hϕ (mul_nonneg hμp.le hx2)
        · exact hmono (mul_pos hμp h0) (mul_pos hμp (lt_of_lt_of_le h0 hx12))
            (mul_le_mul_of_nonneg_left hx12 hμp.le)
      have key := ((lemma_1 ϕ hϕ).2.2 x1 x2 l1 l2 hx1 hx12 hl1p h hpos).2 hcomp
      exact key ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le
  · intro H u hu w hw huw
    have hu' : (0:ℝ) < u := hu
    have hw' : (0:ℝ) < w := hw
    by_cases hw0 : ϕ w = 0
    · have : eta ϕ w = ⊤ := by unfold eta; rw [if_pos hw0]
      rw [this]; exact le_top
    have hwpos : 0 < ϕ w := lt_of_le_of_ne (hϕ.2.1 w) (Ne.symm hw0)
    have hc : Continuous fun μ : ℝ => ϕ (μ * w) :=
      hϕ.1.continuous.comp (continuous_id.mul continuous_const)
    have hev : ∀ᶠ μ in 𝓝 (1:ℝ), 0 < ϕ (μ * w) :=
      (hc.tendsto 1).eventually (lt_mem_nhds (by simpa using hwpos))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set b : ℝ := 1 + ε / 2 with hbdef
    have hb1 : 1 < b := by linarith
    have hbϕ : 0 < ϕ (b * w) := by
      apply hball
      rw [Real.dist_eq, hbdef]
      rw [abs_of_pos (by linarith)]
      linarith
    have hpos : ∀ μ ∈ Icc (1/2 : ℝ) b, 0 < ϕ (μ * w) := fun μ hμ =>
      lt_of_lt_of_le hbϕ (hϕ.2.2.2.2.2 (mul_nonneg (by linarith [hμ.1]) hw'.le)
        (mul_nonneg (by linarith) hw'.le) (mul_le_mul_of_nonneg_right hμ.2 hw'.le))
    have hmonoIcc : MonotoneOn (fun lam => sigDens ϕ u 0 lam / sigDens ϕ w 0 lam)
        (Icc (1/2 : ℝ) b) :=
      (H u w hu'.le huw).mono (fun μ hμ => ⟨by linarith [hμ.1], hpos μ hμ⟩)
    have := ((lemma_1 ϕ hϕ).2.2 u w (1/2) b hu'.le huw (by norm_num) (by linarith) hpos).1
      hmonoIcc 1 ⟨by norm_num, hb1.le⟩
    simpa using this
