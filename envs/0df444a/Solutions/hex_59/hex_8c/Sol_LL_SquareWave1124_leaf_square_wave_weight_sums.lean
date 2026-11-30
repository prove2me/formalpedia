-- Prove2me | solution 1 for LL_SquareWave1124.leaf_square_wave_weight_sums
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T19:18:35.37618+00:00
-- url     : https://prove2.me/submissions/a514ea39-2985-4e6e-a033-9b4180308940

import Mathlib
import Definitions.hex_38.hex_c8.Def_LL_SquareWave1124_sqW

namespace Sol_LL_SquareWave1124

open LL_SquareWave1124 Finset

noncomputable section

lemma natAbs_cast (h : ℤ) : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

def w (Δ : ℝ) (k : ℕ) : ℝ := min (1 / (k : ℝ)) (1 / (Δ * (k : ℝ) ^ 2))

lemma w_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) : 0 ≤ w Δ k :=
  le_min (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (div_nonneg zero_le_one (mul_nonneg hΔ.le (sq_nonneg _)))

lemma sqW_eq {Δ : ℝ} {h : ℤ} (h0 : h ≠ 0) : sqW Δ h = w Δ h.natAbs := by
  unfold sqW w
  rw [if_neg h0, natAbs_cast, sq_abs]

lemma w_le_sq {Δ : ℝ} (k : ℕ) : w Δ k ≤ 1 / Δ * (1 / (k : ℝ) ^ 2) := by
  unfold w
  rw [one_div_mul_one_div]
  exact min_le_right _ _

lemma tel {K : ℕ} (hK : 1 ≤ K) (N : ℕ) : ∑ k ∈ Ioc K N, 1 / (k : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  rcases lt_or_ge N K with hN | hN
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  · have key : ∀ N, K ≤ N → ∑ k ∈ Ioc K N, 1 / (k : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Ioc_succ_top (by omega)]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hK.trans hn)
        have hb : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          push_cast
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have he : 1 / ((n : ℝ) * ((n : ℝ) + 1)) = 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        push_cast at hb he ⊢
        linarith
    have := key N hN
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma sum_inv_sq_le {H : ℕ} (hH : 1 ≤ H) (T : Finset ℕ) (hT : ∀ k ∈ T, H < k) :
    ∑ k ∈ T, 1 / (k : ℝ) ^ 2 ≤ 1 / (H : ℝ) := by
  have hsub : T ⊆ Ioc H (T.sup id) := fun k hk =>
    Finset.mem_Ioc.2 ⟨hT k hk, Finset.le_sup (f := id) hk⟩
  calc ∑ k ∈ T, 1 / (k : ℝ) ^ 2 ≤ ∑ k ∈ Ioc H (T.sup id), 1 / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (H : ℝ) := tel hH _

lemma split3 (S : Finset ℤ) (F : ℤ → ℝ) :
    ∑ h ∈ S, F h = ∑ h ∈ S.filter (fun h => 0 < h), F h + ∑ h ∈ S.filter (fun h => h < 0), F h +
      ∑ h ∈ S.filter (fun h => h = 0), F h := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun h => 0 < h)]
  rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun h => ¬ 0 < h)) (fun h => h < 0)]
  rw [Finset.filter_filter, Finset.filter_filter]
  have e1 : S.filter (fun h => ¬ 0 < h ∧ h < 0) = S.filter (fun h => h < 0) :=
    Finset.filter_congr (fun h _ => by omega)
  have e2 : S.filter (fun h => ¬ 0 < h ∧ ¬ h < 0) = S.filter (fun h => h = 0) :=
    Finset.filter_congr (fun h _ => by omega)
  rw [e1, e2]
  ring

lemma pos_part (S : Finset ℤ) (F : ℤ → ℝ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (T : Finset ℕ)
    (hF : ∀ h ∈ S, 0 < h → F h ≤ g h.natAbs) (hT : ∀ h ∈ S, 0 < h → h.natAbs ∈ T) :
    ∑ h ∈ S.filter (fun h => 0 < h), F h ≤ ∑ k ∈ T, g k := by
  calc ∑ h ∈ S.filter (fun h => 0 < h), F h ≤ ∑ h ∈ S.filter (fun h => 0 < h), g h.natAbs :=
        Finset.sum_le_sum (fun h hh => hF h (Finset.mem_filter.1 hh).1 (Finset.mem_filter.1 hh).2)
    _ = ∑ k ∈ (S.filter (fun h => 0 < h)).image Int.natAbs, g k := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact (Int.natAbs_inj_of_nonneg_of_nonneg (Finset.mem_filter.1 hx).2.le
          (Finset.mem_filter.1 hy).2.le).1 hxy
    _ ≤ ∑ k ∈ T, g k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => hg _)
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hk
        exact hT h (Finset.mem_filter.1 hh).1 (Finset.mem_filter.1 hh).2

lemma neg_part (S : Finset ℤ) (F : ℤ → ℝ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (T : Finset ℕ)
    (hF : ∀ h ∈ S, h < 0 → F h ≤ g h.natAbs) (hT : ∀ h ∈ S, h < 0 → h.natAbs ∈ T) :
    ∑ h ∈ S.filter (fun h => h < 0), F h ≤ ∑ k ∈ T, g k := by
  calc ∑ h ∈ S.filter (fun h => h < 0), F h ≤ ∑ h ∈ S.filter (fun h => h < 0), g h.natAbs :=
        Finset.sum_le_sum (fun h hh => hF h (Finset.mem_filter.1 hh).1 (Finset.mem_filter.1 hh).2)
    _ = ∑ k ∈ (S.filter (fun h => h < 0)).image Int.natAbs, g k := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact (Int.natAbs_inj_of_nonpos_of_nonpos (Finset.mem_filter.1 hx).2.le
          (Finset.mem_filter.1 hy).2.le).1 hxy
    _ ≤ ∑ k ∈ T, g k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => hg _)
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hk
        exact hT h (Finset.mem_filter.1 hh).1 (Finset.mem_filter.1 hh).2

lemma w_sum_le {Δ : ℝ} (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (H : ℕ) :
    ∑ k ∈ Icc 1 H, w Δ k ≤ 3 + Real.log (1 / Δ) := by
  set K := ⌊1 / Δ⌋₊ with hK
  have hK1 : (1 / Δ : ℝ) - 1 < K := by have := Nat.lt_floor_add_one (1 / Δ); linarith
  have hK2 : (K : ℝ) ≤ 1 / Δ := Nat.floor_le (by positivity)
  have h4 : (4 : ℝ) ≤ 1 / Δ := by rw [le_div_iff₀ hΔ]; linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hK1' : 1 ≤ K := by
    have h3 : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast h3
  have p1 : ∑ k ∈ (Icc 1 H).filter (fun k => k ≤ K), w Δ k ≤ 1 + Real.log (1 / Δ) := by
    calc ∑ k ∈ (Icc 1 H).filter (fun k => k ≤ K), w Δ k
        ≤ ∑ k ∈ (Icc 1 H).filter (fun k => k ≤ K), 1 / (k : ℝ) :=
          Finset.sum_le_sum (fun k _ => min_le_left _ _)
      _ ≤ ∑ k ∈ Icc 1 K, 1 / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          omega
      _ ≤ 1 + Real.log (1 / Δ) := by
          have hh := harmonic_le_one_add_log K
          rw [harmonic_eq_sum_Icc] at hh
          push_cast at hh
          have : Real.log K ≤ Real.log (1 / Δ) := Real.log_le_log hKpos hK2
          simp only [one_div] at hh this ⊢
          linarith
  have p2 : ∑ k ∈ (Icc 1 H).filter (fun k => ¬ k ≤ K), w Δ k ≤ 2 := by
    calc ∑ k ∈ (Icc 1 H).filter (fun k => ¬ k ≤ K), w Δ k
        ≤ ∑ k ∈ (Icc 1 H).filter (fun k => ¬ k ≤ K), 1 / Δ * (1 / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun k _ => w_le_sq k)
      _ = 1 / Δ * ∑ k ∈ (Icc 1 H).filter (fun k => ¬ k ≤ K), 1 / (k : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 1 / Δ * (1 / (K : ℝ)) := by
          gcongr
          exact sum_inv_sq_le hK1' _ (fun k hk => by
            simp only [Finset.mem_filter] at hk
            omega)
      _ ≤ 2 := by
          rw [one_div_mul_one_div, div_le_iff₀ (by positivity)]
          have e : Δ * (1 / Δ - 1) = 1 - Δ := by field_simp
          have := mul_lt_mul_of_pos_left hK1 hΔ
          rw [e] at this
          linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 H) (fun k => k ≤ K)]
  linarith

theorem leaf_square_wave_weight_sums :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h) ≤ C * (1 + Real.log (1 / Δ)) ∧
      ∀ S : Finset ℤ, Disjoint S (Finset.Icc (-(H : ℤ)) H) →
        (∑ h ∈ S, sqW Δ h) ≤ C / (Δ * H) := by
  refine ⟨8, by norm_num, fun Δ hΔ hΔ4 H hH => ⟨?_, ?_⟩⟩
  · have hL : 0 ≤ Real.log (1 / Δ) := Real.log_nonneg (by rw [le_div_iff₀ hΔ]; linarith)
    have hw := w_sum_le hΔ hΔ4 H
    rw [split3]
    have hp := pos_part (Finset.Icc (-(H : ℤ)) H) (sqW Δ) (w Δ) (w_nonneg hΔ) (Icc 1 H)
      (fun h _ hh => le_of_eq (sqW_eq hh.ne'))
      (fun h hm hh => by
        rw [Finset.mem_Icc] at hm ⊢
        rcases Int.natAbs_eq h with e | e <;> omega)
    have hn := neg_part (Finset.Icc (-(H : ℤ)) H) (sqW Δ) (w Δ) (w_nonneg hΔ) (Icc 1 H)
      (fun h _ hh => le_of_eq (sqW_eq hh.ne))
      (fun h hm hh => by
        rw [Finset.mem_Icc] at hm ⊢
        rcases Int.natAbs_eq h with e | e <;> omega)
    have hz : ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h = 0), sqW Δ h ≤ 1 := by
      calc ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h = 0), sqW Δ h
          ≤ ∑ h ∈ ({0} : Finset ℤ), sqW Δ h := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun h _ _ => ?_)
            · rw [(Finset.mem_filter.1 hh).2]; exact Finset.mem_singleton_self 0
            · unfold sqW; split_ifs
              · norm_num
              · exact le_min (by positivity) (div_nonneg zero_le_one (mul_nonneg hΔ.le (sq_nonneg _)))
        _ = 1 := by simp [sqW]
    linarith
  · intro S hS
    have hmem : ∀ h ∈ S, H < h.natAbs := fun h hh => by
      have := Finset.disjoint_left.1 hS hh
      rw [Finset.mem_Icc] at this
      rcases Int.natAbs_eq h with e | e <;> omega
    have h0 : ∀ h ∈ S, h ≠ 0 := fun h hh he => by
      have := hmem h hh
      rw [he] at this
      simp at this
    set F : ℤ → ℝ := fun h => 1 / ((h.natAbs : ℕ) : ℝ) ^ 2 with hFdef
    have hT : ∀ k ∈ S.image Int.natAbs, H < k := fun k hk => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hk
      exact hmem h hh
    have hbound := sum_inv_sq_le hH (S.image Int.natAbs) hT
    have hp := pos_part S F (fun k => 1 / (k : ℝ) ^ 2) (fun k => by positivity) (S.image Int.natAbs)
      (fun h _ _ => le_refl _) (fun h hh _ => Finset.mem_image_of_mem _ hh)
    have hn := neg_part S F (fun k => 1 / (k : ℝ) ^ 2) (fun k => by positivity) (S.image Int.natAbs)
      (fun h _ _ => le_refl _) (fun h hh _ => Finset.mem_image_of_mem _ hh)
    have hz : ∑ h ∈ S.filter (fun h => h = 0), F h = 0 :=
      Finset.sum_eq_zero (fun h hh => absurd (Finset.mem_filter.1 hh).2 (h0 h (Finset.mem_filter.1 hh).1))
    have hSF : ∑ h ∈ S, F h ≤ 2 / (H : ℝ) := by
      rw [split3, hz]
      have : (2 : ℝ) / (H : ℝ) = 1 / (H : ℝ) + 1 / (H : ℝ) := by ring
      linarith
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
    calc ∑ h ∈ S, sqW Δ h ≤ ∑ h ∈ S, 1 / Δ * F h := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          rw [sqW_eq (h0 h hh)]
          exact w_le_sq _
      _ = 1 / Δ * ∑ h ∈ S, F h := by rw [Finset.mul_sum]
      _ ≤ 1 / Δ * (2 / (H : ℝ)) := by gcongr
      _ ≤ 8 / (Δ * H) := by
          rw [one_div_mul_eq_div, div_div, mul_comm (H : ℝ) Δ]
          exact div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (mul_pos hΔ hHpos).le

end

end Sol_LL_SquareWave1124

open LL_SquareWave1124 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h) ≤ C * (1 + Real.log (1 / Δ)) ∧
      ∀ S : Finset ℤ, Disjoint S (Finset.Icc (-(H : ℤ)) H) →
        (∑ h ∈ S, sqW Δ h) ≤ C / (Δ * H) := Sol_LL_SquareWave1124.leaf_square_wave_weight_sums
