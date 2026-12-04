-- Prove2me | solution 1 for RobustKZClust.Main.fact_6_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:28:55.67067+00:00
-- url     : https://prove2.me/submissions/fcd6827e-9d12-498d-9ae3-e9d8e16757ec

import Mathlib
import Definitions.hex_1b.hex_d0.Def_RobustKZClust_Main_Cost

open RobustKZClust.Main

lemma rkz_distSet_nonneg {d : ℕ} (x : Pt d) (C : Finset (Pt d)) : 0 ≤ distSet x C := by
  unfold distSet
  split_ifs with h
  · exact Finset.le_inf' h _ (fun c _ => dist_nonneg)
  · exact le_rfl

lemma rkz_cost_eq {d : ℕ} (z : ℕ) (μ : Pt d →₀ ℝ) (C : Finset (Pt d)) :
    cost z μ C = ∑ x ∈ μ.support, μ x * distSet x C ^ z := rfl

lemma rkz_cost_nonneg {d : ℕ} (z : ℕ) (μ : Pt d →₀ ℝ) (hN : ∀ x, ∃ n : ℕ, μ x = n)
    (C : Finset (Pt d)) : 0 ≤ cost z μ C := by
  rw [rkz_cost_eq]
  refine Finset.sum_nonneg (fun x _ => mul_nonneg ?_ (pow_nonneg (rkz_distSet_nonneg x C) _))
  obtain ⟨n, hn⟩ := hN x
  rw [hn]; exact Nat.cast_nonneg n

lemma rkz_one_le {d : ℕ} (μ : Pt d →₀ ℝ) (hN : ∀ x, ∃ n : ℕ, μ x = n) (x : Pt d)
    (hx : x ∈ μ.support) : 1 ≤ μ x := by
  obtain ⟨n, hn⟩ := hN x
  rw [Finsupp.mem_support_iff, hn] at hx
  rw [hn]
  have : n ≠ 0 := by intro h; apply hx; simp [h]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

lemma rkz_grid_dist {d Δ : ℕ} (x y : Pt d) (hx : x ∈ grid d Δ) (hy : y ∈ grid d Δ)
    (hxy : x ≠ y) : 1 ≤ dist x y := by
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  have hab : a ≠ b := by rintro rfl; exact hxy rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  have h1 : (1 : ℝ) ≤ |(a i : ℝ) - b i| := by
    have : (1 : ℤ) ≤ |a i - b i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast this
  rw [dist_eq_norm]
  refine h1.trans ?_
  have := PiLp.norm_apply_le (gridPt a - gridPt b) i
  simpa [gridPt, Real.norm_eq_abs] using this

theorem solution (k z d Δ : ℕ) (hk : 1 ≤ k) (hz : 1 ≤ z) (μ : Pt d →₀ ℝ)
    (hX : ∀ x ∈ μ.support, x ∈ RobustKZClust.Main.grid d Δ) (hN : ∀ x, ∃ n : ℕ, μ x = n) :
    (μ.support.card ≤ k →
      RobustKZClust.Main.opt k z μ = 0 ∧ ∃ C : Finset (Pt d), RobustKZClust.Main.Admissible k C ∧
        RobustKZClust.Main.cost z μ C = 0) ∧
    (k < μ.support.card → (2 : ℝ) ^ ((1 : ℤ) - z) ≤ RobustKZClust.Main.opt k z μ) := by
  have hne : {r | ∃ C : Finset (Pt d), Admissible k C ∧ r = cost z μ C}.Nonempty :=
    ⟨_, {0}, ⟨Finset.singleton_nonempty _, by simpa using hk⟩, rfl⟩
  refine ⟨fun hcard => ?_, fun hcard => ?_⟩
  · -- the support itself (or `{0}`) is an admissible center set of cost `0`
    obtain ⟨C, hCadm, hC⟩ : ∃ C : Finset (Pt d), Admissible k C ∧ cost z μ C = 0 := by
      by_cases hs : μ.support.Nonempty
      · refine ⟨μ.support, ⟨hs, hcard⟩, ?_⟩
        rw [rkz_cost_eq]
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have : distSet x μ.support = 0 := by
          unfold distSet
          rw [dif_pos hs]
          exact le_antisymm (Finset.inf'_le_of_le _ hx (by simp)) (Finset.le_inf' hs _ (fun c _ => dist_nonneg))
        rw [this, zero_pow (by omega), mul_zero]
      · refine ⟨{0}, ⟨Finset.singleton_nonempty _, by simpa using hk⟩, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hs
        rw [rkz_cost_eq, hs, Finset.sum_empty]
    refine ⟨?_, C, hCadm, hC⟩
    apply IsLeast.csInf_eq
    refine ⟨⟨C, hCadm, hC.symm⟩, ?_⟩
    rintro r ⟨C', -, rfl⟩
    exact rkz_cost_nonneg z μ hN C'
  · apply le_csInf hne
    rintro r ⟨C, ⟨hCne, hCk⟩, rfl⟩
    choose f hfC hf using fun x : Pt d => Finset.exists_mem_eq_inf' hCne (fun c => dist x c)
    obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (lt_of_le_of_lt hCk hcard) (f := f) (fun x _ => hfC x)
    have hdx : distSet x C = dist x (f x) := by unfold distSet; rw [dif_pos hCne]; exact hf x
    have hdy : distSet y C = dist y (f x) := by
      unfold distSet; rw [dif_pos hCne, hfxy]; exact hf y
    have hsum : 1 ≤ distSet x C + distSet y C := by
      rw [hdx, hdy]
      calc (1 : ℝ) ≤ dist x y := rkz_grid_dist x y (hX x hx) (hX y hy) hxy
        _ ≤ dist x (f x) + dist y (f x) := dist_triangle_right _ _ _
    set a := distSet x C
    set b := distSet y C
    have ha : 0 ≤ a := rkz_distSet_nonneg x C
    have hb : 0 ≤ b := rkz_distSet_nonneg y C
    have hpow : (1 : ℝ) ≤ 2 ^ (z - 1) * (a ^ z + b ^ z) :=
      (one_pow z).symm.le.trans ((pow_le_pow_left₀ zero_le_one hsum z).trans (add_pow_le ha hb z))
    have hlow : a ^ z + b ^ z ≤ cost z μ C := by
      rw [rkz_cost_eq]
      have hsub : ({x, y} : Finset (Pt d)) ⊆ μ.support := by
        intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      calc a ^ z + b ^ z ≤ μ x * a ^ z + μ y * b ^ z := by
            gcongr
            · exact le_mul_of_one_le_left (pow_nonneg ha _) (rkz_one_le μ hN x hx)
            · exact le_mul_of_one_le_left (pow_nonneg hb _) (rkz_one_le μ hN y hy)
        _ = ∑ t ∈ {x, y}, μ t * distSet t C ^ z := by rw [Finset.sum_pair hxy]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ =>
            mul_nonneg (by obtain ⟨n, hn⟩ := hN t; rw [hn]; exact Nat.cast_nonneg n)
              (pow_nonneg (rkz_distSet_nonneg t C) _))
    have h2 : (2 : ℝ) ^ ((1 : ℤ) - z) * 2 ^ (z - 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      have : ((1 : ℤ) - z) + ((z - 1 : ℕ) : ℤ) = 0 := by omega
      rw [this, zpow_zero]
    have h2pos : (0 : ℝ) < 2 ^ ((1 : ℤ) - z) := zpow_pos (by norm_num) _
    calc (2 : ℝ) ^ ((1 : ℤ) - z) ≤ 2 ^ ((1 : ℤ) - z) * (2 ^ (z - 1) * (a ^ z + b ^ z)) :=
          le_mul_of_one_le_right h2pos.le hpow
      _ = a ^ z + b ^ z := by rw [← mul_assoc, h2, one_mul]
      _ ≤ cost z μ C := hlow
