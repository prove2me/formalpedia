-- Prove2me | solution 1 for ProcessingNetworks.PathCompact.lemma_A_10
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:11:55.577823+00:00
-- url     : https://prove2.me/submissions/00eb97b7-0cf5-4278-8455-3d9721c5555b

import Mathlib
import Definitions.hex_e0.hex_9c.Def_RBMSensitivity_IsRCLL
import Definitions.hex_20.hex_2e.Def_ProcessingNetworks_PathCompact_ConvergesUOC

open Filter Topology ProcessingNetworks.PathCompact
open scoped NNReal

theorem solution (fs : ℕ → ℝ≥0 → ℝ) (hD : ∀ n, RBMSensitivity.IsRCLL (fs n))
    (hmono : ∀ n, Monotone (fs n)) (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hrat : ∀ t : ℝ≥0, (∃ q : ℚ, (q : ℝ) = (t : ℝ)) →
      Tendsto (fun n => fs n t) atTop (𝓝 (f t))) :
    ConvergesUOC fs f := by
  refine ⟨hD, ?_, ?_⟩
  · intro s
    exact ⟨hf.continuousWithinAt, f s, (hf.tendsto s).mono_left nhdsWithin_le_nhds⟩
  · intro t ht
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
    have hcomp : IsCompact (Set.Icc (0:ℝ≥0) ((T:ℝ≥0)+1)) := isCompact_Icc
    have huc := hcomp.uniformContinuousOn_of_continuous hf.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ'⟩ := huc (ε/2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hMpos : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hgrid : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (T * (N+1) + 2),
        |fs n ((k:ℝ≥0)/((N:ℝ≥0)+1)) - f ((k:ℝ≥0)/((N:ℝ≥0)+1))| < ε/2 := by
      rw [Filter.eventually_all_finset]
      intro k _
      have h1 := hrat ((k:ℝ≥0)/((N:ℝ≥0)+1)) ⟨(k:ℚ)/((N:ℚ)+1), by push_cast; simp⟩
      have h2 := Metric.tendsto_nhds.1 h1 (ε/2) (by positivity)
      filter_upwards [h2] with n hn
      rwa [Real.dist_eq] at hn
    filter_upwards [hgrid] with n hn x hx
    have hx0 : (0:ℝ) ≤ (x:ℝ) := x.2
    have hxt : (x:ℝ) ≤ t := hx.2
    set r : ℝ := (x:ℝ) * ((N:ℝ)+1) with hr
    set k : ℕ := ⌊r⌋₊ with hk
    have hrnn : 0 ≤ r := by positivity
    have hk1 : (k:ℝ) ≤ r := Nat.floor_le hrnn
    have hk2 : r < (k:ℝ) + 1 := Nat.lt_floor_add_one r
    have hkle : k < T * (N+1) + 1 := by
      have : r ≤ (T:ℝ) * ((N:ℝ)+1) := by
        rw [hr]; exact mul_le_mul_of_nonneg_right (le_trans hxt hT) hMpos.le
      have h3 : (k:ℝ) ≤ (T:ℝ) * ((N:ℝ)+1) := le_trans hk1 this
      have h4 : k ≤ T * (N+1) := by exact_mod_cast h3
      omega
    set q : ℝ≥0 := (k:ℝ≥0)/((N:ℝ≥0)+1) with hq
    set q' : ℝ≥0 := ((k+1:ℕ):ℝ≥0)/((N:ℝ≥0)+1) with hq'
    have hqR : (q:ℝ) = (k:ℝ)/((N:ℝ)+1) := by rw [hq]; push_cast; rfl
    have hq'R : (q':ℝ) = ((k:ℝ)+1)/((N:ℝ)+1) := by rw [hq']; push_cast; rfl
    have hqx : (q:ℝ) ≤ x := by
      rw [hqR, div_le_iff₀ hMpos]; exact hk1
    have hxq' : (x:ℝ) ≤ q' := by
      rw [hq'R, le_div_iff₀ hMpos]; exact hk2.le
    have hq'x : (q':ℝ) - x ≤ 1/((N:ℝ)+1) := by
      rw [hq'R]
      have : (x:ℝ) ≥ (k:ℝ)/((N:ℝ)+1) := by
        rw [ge_iff_le, div_le_iff₀ hMpos]; exact hk1
      have e : ((k:ℝ)+1)/((N:ℝ)+1) = (k:ℝ)/((N:ℝ)+1) + 1/((N:ℝ)+1) := by ring
      linarith
    have hxq : (x:ℝ) - q ≤ 1/((N:ℝ)+1) := by
      rw [hqR]
      have : (x:ℝ) < ((k:ℝ)+1)/((N:ℝ)+1) := by
        rw [lt_div_iff₀ hMpos]; exact hk2
      have e : ((k:ℝ)+1)/((N:ℝ)+1) = (k:ℝ)/((N:ℝ)+1) + 1/((N:ℝ)+1) := by ring
      linarith
    have hqs : q ∈ Set.Icc (0:ℝ≥0) ((T:ℝ≥0)+1) := by
      refine ⟨bot_le, ?_⟩
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    have hq's : q' ∈ Set.Icc (0:ℝ≥0) ((T:ℝ≥0)+1) := by
      refine ⟨bot_le, ?_⟩
      rw [← NNReal.coe_le_coe]
      push_cast
      have : 1/((N:ℝ)+1) ≤ 1 := by
        rw [div_le_one hMpos]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      linarith
    have hxs : x ∈ Set.Icc (0:ℝ≥0) ((T:ℝ≥0)+1) := by
      refine ⟨bot_le, ?_⟩
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    have hqle : q ≤ x := by rw [← NNReal.coe_le_coe]; exact hqx
    have hxle : x ≤ q' := by rw [← NNReal.coe_le_coe]; exact hxq'
    have hfq : |f x - f q| < ε/2 := by
      have := hδ' x hxs q hqs (by
        rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
        linarith)
      rwa [Real.dist_eq] at this
    have hfq' : |f q' - f x| < ε/2 := by
      have := hδ' q' hq's x hxs (by
        rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
        linarith)
      rwa [Real.dist_eq] at this
    have hgq := hn k (Finset.mem_range.2 (by omega))
    have hgq' := hn (k+1) (Finset.mem_range.2 (by omega))
    have e1 : ((k:ℝ≥0)/((N:ℝ≥0)+1)) = q := rfl
    have e2 : (((k+1:ℕ):ℝ≥0)/((N:ℝ≥0)+1)) = q' := rfl
    rw [e1] at hgq
    rw [e2] at hgq'
    have m1 := hmono n hqle
    have m2 := hmono n hxle
    rw [Real.dist_eq]
    rw [abs_lt] at *
    constructor <;> linarith [hfq.1, hfq.2, hfq'.1, hfq'.2, hgq.1, hgq.2, hgq'.1, hgq'.2]
