-- Prove2me | solution 1 for BoundedRandDistortion.theorem_2_8_characterisation
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:21:37.920972+00:00
-- url     : https://prove2.me/submissions/5c242b52-880b-4965-b6ad-8c3725b3f65e

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector
import Theorems.hex_77.hex_ef.Thm_BoundedRandDistortion_fact_2_6_tail
import Theorems.hex_df.hex_9c.Thm_BoundedRandDistortion_fact_2_7_star

open BoundedRandDistortion MeasureTheory

private theorem frac_compl {V : Type*} [Fintype V] [Nonempty V] (P : V → Prop) :
    1 - voterFrac V P = voterFrac V (fun v => ¬ P v) := by
  classical
  unfold voterFrac
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul, add_comm]
  have h := @Finset.card_filter_add_card_filter_not V Finset.univ P
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm

private theorem mean_tail {V : Type*} [Fintype V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    IntegrableOn (fun t => voterFrac V (fun v => t < f v)) (Set.Ioi (0 : ℝ)) ∧
    (∫ t in Set.Ioi (0 : ℝ), voterFrac V (fun v => t < f v)) =
      (∑ v, f v) / Fintype.card V := by
  classical
  let g (v : V) := (Set.Ioo 0 (f v)).indicator (fun _ => (1 : ℝ))
  have hg (v : V) : Integrable (g v) := by
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp [Real.volume_Ioo]))
  have hF : (Set.Ioi (0:ℝ)).indicator (fun t => voterFrac V (fun v => t < f v)) =
      fun t => (∑ v, g v t) / Fintype.card V := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), voterFrac]
      have hs : (∑ v, g v t) = ((Finset.univ.filter (fun v => t < f v)).card : ℝ) := by
        simpa only [g, Set.indicator, Set.mem_Ioo, ht, true_and] using
          (Finset.sum_boole (R := ℝ) (fun v => t < f v) Finset.univ)
      rw [hs]
    · simp [Set.indicator, ht, g]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, hF]
    exact (integrable_finsetSum _ (fun i _ => hg i)).div_const _
  rw [← integral_indicator measurableSet_Ioi, hF, integral_div,
    integral_finsetSum _ (fun i _ => hg i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (hf i)]
  simp

private theorem min_bounds {V C : Type*} [Fintype V] [Fintype C] (E : Election V C)
    (B : BiasedVector C) (j : C) (v : V) :
    0 ≤ minBelow E B j v ∧ minBelow E B j v ≤ B.x j := by
  classical
  unfold minBelow
  constructor
  · exact (Finset.le_inf'_iff _ _).mpr (fun i _ => B.nonneg i)
  · apply Finset.inf'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩

private theorem score_identity {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) :
    Rint E B = 2 * scB E B B.istar := by
  classical
  have hnon (v : V) : 0 ≤ 2 * dStar E B v := by
    unfold dStar
    rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.le_sup'_of_le _ (b := (B.istar, B.istar))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩) (le_of_eq (sub_self _).symm)
  have hi (v : V) : dB E B B.istar v = dStar E B v := by
    obtain ⟨hn, hu⟩ := min_bounds E B B.istar v
    rw [B.zero_at] at hu
    rw [dB, le_antisymm hu hn, add_zero]
  unfold Rint
  calc
    _ = ∫ t in Set.Ioi (0:ℝ), voterFrac V (fun v => t < 2 * dStar E B v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [rFun, ← fact_2_7_star E B t (Set.mem_Ioi.mp ht).le, frac_compl]
      simp only [not_le]
    _ = _ := by
      rw [(mean_tail (fun v => 2 * dStar E B v) hnon).2, ← Finset.mul_sum, scB, mul_div_assoc]
      simp_rw [hi]

private theorem istar_min_below {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (B : BiasedVector C) (v : V) :
    minBelow E B B.istar v = 0 := by
  obtain ⟨hl, hu⟩ := min_bounds E B B.istar v
  rw [B.zero_at] at hu
  exact le_antisymm hu hl

private theorem excess_identity {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (D : C → ℝ) :
    Lint E B D = ∑ j, D j * (scB E B j - scB E B B.istar) := by
  classical
  let T (j : C) (t : ℝ) := voterFrac V (fun v => t < minBelow E B j v)
  have hT (j : C) := mean_tail (minBelow E B j) (fun v => (min_bounds E B j v).1)
  have ht (j : C) : IntegrableOn (fun t => T j t * D j) (Set.Ioi (0:ℝ)) :=
    (hT j).1.mul_const _
  unfold Lint
  calc
    _ = ∫ t in Set.Ioi (0:ℝ), ∑ j, T j t * D j := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      unfold ell
      refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
      · intro j _
        rw [← fact_2_6_tail E B j t (Set.mem_Ioi.mp ht).le]
        simp only [T, dB, add_sub_cancel_left]
      · intro j hj hn
        have h : B.x j ≤ t := by simpa [lowerSet] using hn
        have hempty : (Finset.univ.filter fun v => t < minBelow E B j v) = ∅ :=
          Finset.filter_eq_empty_iff.mpr (fun v _ => not_lt_of_ge ((min_bounds E B j v).2.trans h))
        simp only [T, voterFrac, hempty, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => ht j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_mul_const, mul_comm]
      congr 1
      unfold T
      rw [(hT j).2, scB, scB, ← sub_div, ← Finset.sum_sub_distrib]
      simp only [dB, istar_min_below, add_zero, add_sub_cancel_left]

private theorem centered {C : Type*} [Fintype C] {D : C → ℝ} (hD : IsLottery D)
    (f : C → ℝ) (x : ℝ) :
    (∑ j, D j * (f j - x)) = (∑ j, D j * f j) - x := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hD.2, one_mul]

private theorem bias_bounds {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (B : BiasedVector C) (j : C) (v : V) :
    0 ≤ dStar E B v ∧ B.x j ≤ 2 * dStar E B v + minBelow E B j v := by
  classical
  have h (a b : C) (ha : weakPref E v a b) : B.x a - B.x b ≤ 2 * dStar E B v := by
    unfold dStar
    rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.le_sup'_of_le _ (b := (a, b))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) le_rfl
  constructor
  · linarith [h j j (Or.inl rfl)]
  · rw [add_comm, ← sub_le_iff_le_add]
    unfold minBelow
    apply (Finset.le_inf'_iff _ _).mpr
    intro k hk
    linarith [h j k (Finset.mem_filter.mp hk).2]

private theorem realize_bias {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (B : BiasedVector C) :
    ∃ d : V ⊕ C → V ⊕ C → ℝ, IsPseudometric d ∧ IsConsistent E d ∧
      ∀ j v, d (.inr j) (.inl v) = dB E B j v := by
  classical
  let f : V ⊕ C → V → ℝ := Sum.elim
    (fun v w => if v = w then 0 else dStar E B v + dStar E B w)
    (fun j w => dB E B j w)
  let d := fun a b => dist (f a) (f b)
  have hd (j : C) (v : V) : d (.inr j) (.inl v) = dB E B j v := by
    have h₁ := bias_bounds E B j v
    have h₂ := min_bounds E B j v
    have hn : 0 ≤ dB E B j v := by unfold dB; linarith [h₁.1,h₂.1]
    unfold d
    apply le_antisymm
    · refine (dist_pi_le_iff hn).mpr ?_
      intro w
      rw [Real.dist_eq]
      change |dB E B j w - (if v = w then 0 else dStar E B v + dStar E B w)| ≤ dB E B j v
      split
      · rename_i hv
        subst w
        rw [sub_zero, abs_of_nonneg hn]
      · have h₃ := min_bounds E B j w
        unfold dB
        rw [abs_le]
        constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₃.1,h₃.2]
    · have h := dist_le_pi_dist (f (.inr j)) (f (.inl v)) v
      simpa only [Real.dist_eq, f, Sum.elim_inr, Sum.elim_inl, if_true,
        sub_zero, abs_of_nonneg hn] using h
  refine ⟨d, ⟨fun _ _ => dist_nonneg, fun _ => dist_self _,
    fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩, ?_, hd⟩
  intro v i j hij
  rw [hd, hd, dB, dB]
  apply add_le_add_right
  have hrel (k : C) (hjk : weakPref E v j k) : weakPref E v i k := by
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    · let _ := E.strictTotal v
      exact Or.inr (trans_of (E.prefers v) hij hjk)
  unfold minBelow
  apply (Finset.le_inf'_iff _ _).mpr
  intro k hk
  apply Finset.inf'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel k (Finset.mem_filter.mp hk).2⟩

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsLottery D) (lam : ℝ) (hlam : 0 ≤ lam) :
    LotteryDistortionAtMost E D (1 + 2 * lam) ↔
      ∀ B : BiasedVector C, Lint E B D ≤ lam * Rint E B := by
  classical
  constructor
  · intro h B
    obtain ⟨d, hd, hcd, hx⟩ := realize_bias E B
    have heq (j : C) : socialCost d j = scB E B j := by
      unfold socialCost scB
      simp_rw [hx]
    have he := h d hd hcd B.istar
    unfold expectedCost at he
    simp_rw [heq] at he
    rw [excess_identity, centered hD (scB E B), score_identity]
    linarith
  · intro h d hd hcd i
    let B : BiasedVector C :=
      ⟨fun j => d (.inr j) (.inr i), i, fun j => hd.1 _ _, hd.2.1 _⟩
    have hc (v : V) (a b : C) (hw : weakPref E v a b) :
        d (.inr a) (.inl v) ≤ d (.inr b) (.inl v) := by
      rcases hw with rfl | hlt
      · exact le_rfl
      · exact hcd v a b hlt
    have htri := hd.2.2.2
    have hstar (v : V) : dStar E B v ≤ d (.inr i) (.inl v) := by
      unfold dStar
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      apply (Finset.sup'_le_iff _ _).mpr
      rintro ⟨a,b⟩ hab
      change d (.inr a) (.inr i) - d (.inr b) (.inr i) ≤ _
      have hp := hc v a b (Finset.mem_filter.mp hab).2
      linarith [htri (.inr a) (.inl v) (.inr i), htri (.inr b) (.inr i) (.inl v),
        hd.2.2.1 (.inl v) (.inr i)]
    have hcost : scB E B B.istar ≤ socialCost d i := by
      unfold scB socialCost
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro v _
      rw [dB, istar_min_below, add_zero]
      exact hstar v
    have hgap (j : C) : socialCost d j - socialCost d i ≤ scB E B j - scB E B B.istar := by
      unfold socialCost scB
      rw [← sub_div, ← sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro v _
      rw [dB, dB, istar_min_below, add_zero, add_sub_cancel_left]
      unfold minBelow
      apply (Finset.le_inf'_iff _ _).mpr
      intro k hk
      change _ ≤ d (.inr k) (.inr i)
      linarith [hc v j k (Finset.mem_filter.mp hk).2, htri (.inr k) (.inr i) (.inl v)]
    have he : expectedCost d D - socialCost d i ≤ Lint E B D := by
      rw [excess_identity, expectedCost, ← centered hD (socialCost d)]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hgap j) (hD.1 j))
    have hi := he.trans (h B)
    rw [score_identity] at hi
    linarith [mul_le_mul_of_nonneg_left hcost hlam]
