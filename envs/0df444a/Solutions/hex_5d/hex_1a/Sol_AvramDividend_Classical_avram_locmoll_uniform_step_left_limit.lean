-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_uniform_step_left_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:36:00.0644+00:00
-- url     : https://prove2.me/submissions/2cd19530-aac1-4b34-8324-cb01d35762f2

import Mathlib
import Theorems.hex_38.hex_46.Thm_AvramDividend_Classical_avram_p2_34dbea70_uniform_source_jump_cells_sided_limits
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Identify the unique half-open cell and pass to its strictly left endpoint limit. -/
theorem solution
    (T θ : ℝ≥0) (hθ : θ ≤ T) (Y : ℝ≥0 → ℝ)
    (hY : ∀ t : ℝ≥0, 0 < t → Tendsto Y (𝓝[<] t) (𝓝 (Function.leftLim Y t)))
    (F : ℝ≥0 → ℝ → ℝ) (hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ s < θ, |F s (Y s)| ≤ B) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T/((n : ℝ≥0)+1)
    let c : ℕ → ℕ → ℝ := fun n i => if u n i < θ then F (u n i) (Y (u n i)) else 0
    let μ : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
    let S : ℕ → ℝ → ℝ := fun n t => ∑ i ∈ Finset.range (n+1),
      if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0
    ∀ᵐ t ∂μ, Tendsto (fun n => S n t) atTop
      (𝓝 (if t ≤ (θ : ℝ) then F t.toNNReal (Function.leftLim Y t.toNNReal) else 0)) := by
  classical
  intro u c μ S
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [] with t ht
  have ht0 : 0 < t := ht.1
  have htT : t ≤ (T : ℝ) := ht.2
  have htcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht0.le
  have htpos : 0 < t.toNNReal := by exact_mod_cast htcoe ▸ ht0
  have htbound : t.toNNReal ≤ T := by exact_mod_cast htcoe ▸ htT
  have hTpos : 0 < T := htpos.trans_le htbound
  obtain ⟨i, hi, hil, _⟩ :=
    avram_p2_34dbea70_uniform_source_jump_cells_sided_limits T t.toNNReal hTpos htpos htbound
  have hi' (n : ℕ) : i n ∈ Finset.range (n+1) ∧
      u n (i n) < t.toNNReal ∧ t.toNNReal ≤ u n (i n+1) := by
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hi n).1), ?_, ?_⟩
    · simpa only [u, mul_div_assoc] using (hi n).2.1
    · simpa only [u, mul_div_assoc] using (hi n).2.2
  have hl : Tendsto (fun n => u n (i n)) atTop (𝓝[<] t.toNNReal) := by
    simpa only [u, mul_div_assoc] using hil
  have hu_le (n j : ℕ) (hj : j ≤ n+1) : u n j ≤ T := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ≥0)+1)).2
    have hcast : (j : ℝ≥0) ≤ (n : ℝ≥0)+1 := by exact_mod_cast hj
    simpa only [mul_comm T] using mul_le_mul_of_nonneg_right hcast (by positivity)
  have hcell (n j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      t ∈ Ioc (u n j : ℝ) (u n (j+1) : ℝ) ↔ j = i n := by
    obtain ⟨k,hk,hkm,huniq⟩ :=
      avram_locmoll_band_clipped_grid_unique T T le_rfl id n t ht
    have hclip (a : ℕ) (ha : a ∈ Finset.range (n+1))
        (hm : t ∈ Ioc (u n a : ℝ) (u n (a+1) : ℝ)) : a = k := by
      apply huniq a ha
      have h1 := hu_le n a (Nat.le_of_lt (Finset.mem_range.mp ha))
      have h2 := hu_le n (a+1) (Finset.mem_range.mp ha)
      simpa only [id_eq, min_eq_left h1, min_eq_left h2, u] using hm
    have him : t ∈ Ioc (u n (i n) : ℝ) (u n (i n+1) : ℝ) := by
      rw [← htcoe]
      exact ⟨NNReal.coe_lt_coe.mpr (hi' n).2.1, NNReal.coe_le_coe.mpr (hi' n).2.2⟩
    constructor
    · intro hm
      exact (hclip j hj hm).trans (hclip (i n) (hi' n).1 him).symm
    · rintro rfl
      exact him
  have hs (n : ℕ) : S n t = c n (i n) := by
    dsimp [S]
    rw [Finset.sum_eq_single_of_mem (i n) (hi' n).1]
    · rw [if_pos ((hcell n (i n) (hi' n).1).2 rfl)]
    · intro j hj hne
      exact if_neg (fun hh => hne ((hcell n j hj).1 hh))
  simp only [hs]
  have htime : Tendsto (fun n => u n (i n)) atTop (𝓝 t.toNNReal) :=
    hl.mono_right nhdsWithin_le_nhds
  by_cases h : t ≤ (θ : ℝ)
  · rw [if_pos h]
    have htθ : t.toNNReal ≤ θ := by exact_mod_cast htcoe ▸ h
    have hc (n : ℕ) : c n (i n) = F (u n (i n)) (Y (u n (i n))) :=
      if_pos ((hi' n).2.1.trans_le htθ)
    simp only [hc]
    exact (hF.tendsto _).comp (htime.prodMk_nhds ((hY _ htpos).comp hl))
  · rw [if_neg h]
    have htθ : θ < t.toNNReal := by exact_mod_cast htcoe ▸ lt_of_not_ge h
    have he : ∀ᶠ n in atTop, θ < u n (i n) :=
      htime.eventually (lt_mem_nhds htθ)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    exact (if_neg (not_lt_of_ge hn.le)).symm
