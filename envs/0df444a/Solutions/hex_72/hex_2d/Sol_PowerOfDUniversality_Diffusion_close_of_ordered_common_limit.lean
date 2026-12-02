-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.close_of_ordered_common_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:35:04.732193+00:00
-- url     : https://prove2.me/submissions/7ed040c6-6889-43f1-88eb-87f47346d6fe

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss
import Theorems.hex_92.hex_e7.Thm_PowerOfDUniversality_Diffusion_solves24_continuous

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.K2D

open PowerOfDUniversality.Diffusion

/-! ### Countable time set and path functionals -/

/-- The point `q·t` (clamped to `[0, t]`) of the countable time set. -/
noncomputable def pt (t : ℝ) (q : ℚ) : ℝ≥0 := (max 0 (min 1 (q : ℝ)) * t).toNNReal

lemma pt_coe {t : ℝ} (ht : 0 ≤ t) (q : ℚ) : ((pt t q : ℝ≥0) : ℝ) = max 0 (min 1 (q : ℝ)) * t :=
  Real.coe_toNNReal _ (mul_nonneg (le_max_left _ _) ht)

lemma pt_mem {t : ℝ} (ht : 0 ≤ t) (q : ℚ) : ((pt t q : ℝ≥0) : ℝ) ∈ Icc 0 t := by
  rw [pt_coe ht]
  refine ⟨mul_nonneg (le_max_left _ _) ht, ?_⟩
  have h1 : max 0 (min 1 (q : ℝ)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  nlinarith [le_max_left 0 (min 1 (q : ℝ))]

/-- Tail mass above level `K`, in `[0, ∞]`. -/
noncomputable def tailE (K : ℕ) (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' i, if K ≤ i then ENNReal.ofReal |z i| else 0

/-- Real tail mass above level `K`. -/
noncomputable def tailR (K : ℕ) (z : ℕ → ℝ) : ℝ := ∑' i, if K ≤ i then |z i| else 0

/-- The finite-coordinate functional `∑_{m ≤ K} ∑_{m ≤ j < K} z_j`. -/
noncomputable def Fz (K : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.Ico m K, z j

lemma measurable_tailE (K : ℕ) : Measurable (tailE K) := by
  unfold tailE
  refine Measurable.ennreal_tsum fun i => ?_
  split_ifs
  · exact ENNReal.measurable_ofReal.comp (measurable_pi_apply i).abs
  · exact measurable_const

lemma measurable_Fz (K : ℕ) : Measurable (Fz K) := by
  unfold Fz
  refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun j _ => measurable_pi_apply j

lemma l1_split (K : ℕ) (a b : ℕ → ℝ) :
    PowerOfDUniversality.Fluid.l1dist a b ≤
      ENNReal.ofReal (∑ i ∈ Finset.range K, |a i - b i|) + (tailE K a + tailE K b) := by
  unfold PowerOfDUniversality.Fluid.l1dist tailE
  rw [← ENNReal.tsum_add]
  have hsplit : ∀ i, ENNReal.ofReal |a i - b i| ≤
      (if i ∈ Finset.range K then ENNReal.ofReal |a i - b i| else 0) +
      ((if K ≤ i then ENNReal.ofReal |a i| else 0) + (if K ≤ i then ENNReal.ofReal |b i| else 0)) := by
    intro i
    by_cases hi : K ≤ i
    · have : i ∉ Finset.range K := by simp; omega
      rw [if_neg this, if_pos hi, if_pos hi, zero_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
    · have : i ∈ Finset.range K := by simp; omega
      rw [if_pos this]; exact le_self_add
  refine (ENNReal.tsum_le_tsum hsplit).trans ?_
  rw [ENNReal.tsum_add, ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
  gcongr
  rw [tsum_eq_sum (s := Finset.range K) (fun i hi => if_neg hi)]
  exact (Finset.sum_congr rfl fun i hi => if_pos hi).le

lemma tailE_le (K : ℕ) (a b : ℕ → ℝ) :
    tailE K a ≤ tailE K b + PowerOfDUniversality.Fluid.l1dist a b := by
  unfold tailE PowerOfDUniversality.Fluid.l1dist
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs
  · rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := abs_sub_abs_le_abs_sub (a i) (b i); linarith
  · exact bot_le

lemma Fz_lip (K : ℕ) (a b : ℕ → ℝ) :
    ENNReal.ofReal |Fz K a - Fz K b| ≤ (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.l1dist a b := by
  have h1 : |Fz K a - Fz K b| ≤ (K + 1 : ℝ) * ∑ j ∈ Finset.range K, |a j - b j| := by
    unfold Fz
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ m ∈ Finset.range (K + 1), |∑ j ∈ Finset.Ico m K, a j - ∑ j ∈ Finset.Ico m K, b j| ≤
        ∑ j ∈ Finset.range K, |a j - b j| := by
      intro m _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj; simp [Finset.mem_Ico] at hj ⊢; omega
      · intro _ _ _; exact abs_nonneg _
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ENNReal.ofReal (∑ j ∈ Finset.range K, |a j - b j|) ≤
      PowerOfDUniversality.Fluid.l1dist a b := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    exact ENNReal.sum_le_tsum _
  calc ENNReal.ofReal |Fz K a - Fz K b|
      ≤ ENNReal.ofReal ((K + 1 : ℝ) * ∑ j ∈ Finset.range K, |a j - b j|) := ENNReal.ofReal_le_ofReal h1
    _ = (K + 1 : ℝ≥0∞) * ENNReal.ofReal (∑ j ∈ Finset.range K, |a j - b j|) := by
        rw [ENNReal.ofReal_mul (by positivity)]; norm_cast
    _ ≤ (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.l1dist a b := by gcongr

lemma summable_tail (K : ℕ) (a : ℕ → ℝ) (ha : Summable a) :
    Summable (fun i => if K ≤ i then |a i| else 0) :=
  Summable.of_nonneg_of_le (fun i => by split_ifs <;> simp [abs_nonneg])
    (fun i => by split_ifs <;> simp [abs_nonneg]) ha.abs

lemma tailR_nonneg (K : ℕ) (a : ℕ → ℝ) : 0 ≤ tailR K a :=
  tsum_nonneg fun i => by split_ifs <;> simp [abs_nonneg]

lemma tailE_eq (K : ℕ) (a : ℕ → ℝ) (ha : Summable a) : tailE K a = ENNReal.ofReal (tailR K a) := by
  unfold tailE tailR
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => by split_ifs <;> simp [abs_nonneg])
    (summable_tail K a ha)]
  congr 1; funext i; split_ifs <;> simp

/-- The pathwise bound at one time for two summable states with ordered tails. -/
lemma state_bound (K : ℕ) (a b : ℕ → ℝ) (ha : Summable a) (hb : Summable b)
    (hord : ∀ m : ℕ, 0 ≤ ∑' i, (if m ≤ i then a i - b i else 0)) :
    PowerOfDUniversality.Fluid.l1dist a b ≤
        2 * ENNReal.ofReal (Fz K a - Fz K b) + (4 * K + 2 : ℝ≥0∞) * (tailE K a + tailE K b) ∧
      -((K + 1 : ℝ) * (tailR K a + tailR K b)) ≤ Fz K a - Fz K b := by
  set τ := tailR K a + tailR K b with hτ
  have hτ0 : 0 ≤ τ := add_nonneg (tailR_nonneg K a) (tailR_nonneg K b)
  set A : ℕ → ℝ := fun m => ∑ j ∈ Finset.Ico m K, (a j - b j) with hAdef
  have hsumR : Summable (fun i => if K ≤ i then a i - b i else 0) :=
    Summable.of_norm_bounded (g := fun i => |a i| + |b i|) (ha.abs.add hb.abs) (fun i => by
      split_ifs
      · simpa [Real.norm_eq_abs] using abs_sub (a i) (b i)
      · simp [abs_nonneg, add_nonneg])
  have hR : |∑' i, (if K ≤ i then a i - b i else 0)| ≤ τ := by
    have h1 : ‖∑' i, (if K ≤ i then a i - b i else 0)‖ ≤
        ∑' i, ‖(if K ≤ i then a i - b i else 0)‖ :=
      norm_tsum_le_tsum_norm hsumR.norm
    have h2 : ∑' i, ‖(if K ≤ i then a i - b i else 0)‖ ≤
        ∑' i, ((if K ≤ i then |a i| else 0) + (if K ≤ i then |b i| else 0)) := by
      refine hsumR.norm.tsum_le_tsum (fun i => ?_) ((summable_tail K a ha).add (summable_tail K b hb))
      split_ifs
      · simpa [Real.norm_eq_abs] using abs_sub (a i) (b i)
      · simp
    rw [Summable.tsum_add (summable_tail K a ha) (summable_tail K b hb)] at h2
    have h3 := h1.trans h2
    rw [Real.norm_eq_abs] at h3
    simpa only [hτ, tailR] using h3
  have hA : ∀ m, m ≤ K → -τ ≤ A m := by
    intro m hm
    have hsplit : ∑' i, (if m ≤ i then a i - b i else 0) =
        A m + ∑' i, (if K ≤ i then a i - b i else 0) := by
      have hterm : ∀ i, (if m ≤ i then a i - b i else 0) =
          (if i ∈ Finset.Ico m K then a i - b i else 0) + (if K ≤ i then a i - b i else 0) := by
        intro i
        by_cases h1 : K ≤ i
        · have : i ∉ Finset.Ico m K := by simp [Finset.mem_Ico]; omega
          rw [if_neg this, if_pos h1, if_pos (by omega)]; ring
        · rw [if_neg h1, add_zero]
          by_cases h2 : m ≤ i
          · rw [if_pos h2, if_pos (Finset.mem_Ico.mpr ⟨h2, by omega⟩)]
          · rw [if_neg h2, if_neg (by simp [Finset.mem_Ico]; omega)]
      rw [tsum_congr hterm, Summable.tsum_add
        (summable_of_ne_finset_zero (s := Finset.Ico m K) (fun i hi => if_neg hi)) hsumR,
        tsum_eq_sum (s := Finset.Ico m K) (fun i hi => if_neg hi)]
      simp only [hAdef]
      congr 1
      exact Finset.sum_congr rfl fun i hi => if_pos hi
    have := hord m
    rw [hsplit] at this
    have := le_abs_self (∑' i, (if K ≤ i then a i - b i else 0))
    linarith
  have hFz : Fz K a - Fz K b = ∑ m ∈ Finset.range (K + 1), A m := by
    unfold Fz
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [← Finset.sum_sub_distrib]
  have hAK : A K = 0 := by simp [hAdef]
  have hd : ∀ i, i < K → a i - b i = A i - A (i + 1) := by
    intro i hi
    simp only [hAdef]
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]; ring
  have habs : ∀ m, m ≤ K → |A m| ≤ A m + 2 * τ := by
    intro m hm
    have := hA m hm
    rcases le_or_gt 0 (A m) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  have hsum1 : ∑ i ∈ Finset.range K, A i = ∑ m ∈ Finset.range (K + 1), A m := by
    rw [Finset.sum_range_succ, hAK, add_zero]
  have hsum2 : ∑ i ∈ Finset.range K, A (i + 1) = ∑ m ∈ Finset.range (K + 1), A m - A 0 := by
    rw [Finset.sum_range_succ']; ring
  have hmain : ∑ i ∈ Finset.range K, |a i - b i| ≤ 2 * (Fz K a - Fz K b) + (4 * K + 1) * τ := by
    calc ∑ i ∈ Finset.range K, |a i - b i|
        = ∑ i ∈ Finset.range K, |A i - A (i + 1)| :=
          Finset.sum_congr rfl fun i hi => by rw [hd i (Finset.mem_range.mp hi)]
      _ ≤ ∑ i ∈ Finset.range K, ((A i + 2 * τ) + (A (i + 1) + 2 * τ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          exact (abs_sub _ _).trans (add_le_add (habs i hi'.le) (habs (i + 1) hi'))
      _ = ∑ i ∈ Finset.range K, A i + ∑ i ∈ Finset.range K, A (i + 1) + 4 * K * τ := by
          rw [← Finset.sum_add_distrib]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ 2 * (Fz K a - Fz K b) + (4 * K + 1) * τ := by
          rw [hsum1, hsum2, ← hFz]
          have := hA 0 (Nat.zero_le _)
          linarith
  refine ⟨?_, ?_⟩
  · have htail : tailE K a + tailE K b = ENNReal.ofReal τ := by
      rw [tailE_eq K a ha, tailE_eq K b hb, ← ENNReal.ofReal_add (tailR_nonneg K a) (tailR_nonneg K b)]
    refine (l1_split K a b).trans ?_
    rw [htail]
    calc ENNReal.ofReal (∑ i ∈ Finset.range K, |a i - b i|) + ENNReal.ofReal τ
        ≤ ENNReal.ofReal (2 * (Fz K a - Fz K b) + (4 * K + 1) * τ) + ENNReal.ofReal τ := by
          gcongr
      _ ≤ (ENNReal.ofReal (2 * (Fz K a - Fz K b)) + ENNReal.ofReal ((4 * K + 1) * τ)) +
            ENNReal.ofReal τ := by gcongr; exact ENNReal.ofReal_add_le
      _ = 2 * ENNReal.ofReal (Fz K a - Fz K b) + (4 * K + 2 : ℝ≥0∞) * ENNReal.ofReal τ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
          have e1 : ENNReal.ofReal 2 = 2 := by norm_num
          have e2 : ENNReal.ofReal (4 * K + 1) = (4 * K + 1 : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
            simp
          rw [e1, e2, add_assoc]
          congr 1
          ring
  · rw [hFz]
    have : ∑ m ∈ Finset.range (K + 1), (-τ) ≤ ∑ m ∈ Finset.range (K + 1), A m :=
      Finset.sum_le_sum fun m hm => hA m (by have := Finset.mem_range.mp hm; omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith

lemma l1dist_comm (a b : ℕ → ℝ) :
    PowerOfDUniversality.Fluid.l1dist a b = PowerOfDUniversality.Fluid.l1dist b a := by
  unfold PowerOfDUniversality.Fluid.l1dist
  congr 1; funext i; rw [abs_sub_comm]

lemma pt_eq {t : ℝ} (ht : 0 ≤ t) (q : ℚ) (h0 : 0 ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1) :
    ((pt t q : ℝ≥0) : ℝ) = q * t := by
  rw [pt_coe ht, min_eq_right h1, max_eq_right h0]

/-- Supremum of the tail mass over the countable time set. -/
noncomputable def TS (K : ℕ) (t : ℝ) (x : ℝ≥0 → ℕ → ℝ) : ℝ≥0∞ := ⨆ q : ℚ, tailE K (x (pt t q))

/-- Oscillation of `Fz ∘ x` over pairs of points of the countable time set at distance `≤ δ`. -/
noncomputable def Osc (K : ℕ) (t δ : ℝ) (x : ℝ≥0 → ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ q : ℚ, ⨆ q' : ℚ, if |((pt t q : ℝ≥0) : ℝ) - pt t q'| ≤ δ then
    ENNReal.ofReal |Fz K (x (pt t q)) - Fz K (x (pt t q'))| else 0

/-- The grid point `j t / J`. -/
noncomputable def gq (J j : ℕ) : ℚ := (j : ℚ) / J

/-- Largest positive part of `Fz ∘ x − Fz ∘ y` on the grid `j t / J`, `j ≤ J`. -/
noncomputable def Gmax (K : ℕ) (t : ℝ) (J : ℕ) (x y : ℝ≥0 → ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ j : Fin (J + 1), ENNReal.ofReal (Fz K (x (pt t (gq J j))) - Fz K (y (pt t (gq J j))))

lemma measurable_TS (K : ℕ) (t : ℝ) : Measurable (TS K t) :=
  Measurable.iSup fun q => (measurable_tailE K).comp (measurable_pi_apply _)

lemma measurable_Osc (K : ℕ) (t δ : ℝ) : Measurable (Osc K t δ) := by
  refine Measurable.iSup fun q => Measurable.iSup fun q' => ?_
  split_ifs
  · exact ENNReal.measurable_ofReal.comp
      (((measurable_Fz K).comp (measurable_pi_apply _)).sub
        ((measurable_Fz K).comp (measurable_pi_apply _))).abs
  · exact measurable_const

lemma measurable_Gmax (K : ℕ) (t : ℝ) (J : ℕ) :
    Measurable (fun p : (ℝ≥0 → ℕ → ℝ) × (ℝ≥0 → ℕ → ℝ) => Gmax K t J p.1 p.2) :=
  Measurable.iSup fun j => ENNReal.measurable_ofReal.comp
    (((measurable_Fz K).comp ((measurable_pi_apply _).comp measurable_fst)).sub
      ((measurable_Fz K).comp ((measurable_pi_apply _).comp measurable_snd)))

lemma pt_gq {t : ℝ} (ht : 0 ≤ t) (J j : ℕ) (hJ : 1 ≤ J) (hj : j ≤ J) :
    ((pt t (gq J j) : ℝ≥0) : ℝ) = j * t / J := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [pt_eq ht]
  · simp [gq]; ring
  · simp [gq]; positivity
  · simp only [gq, Rat.cast_div, Rat.cast_natCast]
    rw [div_le_one hJ']; exact_mod_cast hj

/-- Approximation of a time `s ∈ [0, t]` from the right by a point of the countable set lying
within `t / J` of a grid point, for two right-continuous paths simultaneously. -/
lemma approx (t : ℝ) (ht : 0 ≤ t) (J : ℕ) (hJ : 1 ≤ J) (x y : ℝ → ℕ → ℝ)
    (hx : ∀ s, 0 ≤ s → Tendsto (fun s' => PowerOfDUniversality.Fluid.l1dist (x s') (x s))
      (𝓝[≥] s) (𝓝 0))
    (hy : ∀ s, 0 ≤ s → Tendsto (fun s' => PowerOfDUniversality.Fluid.l1dist (y s') (y s))
      (𝓝[≥] s) (𝓝 0))
    (s : ℝ) (hs : s ∈ Icc 0 t) (θ : ℝ≥0∞) (hθ : 0 < θ) :
    ∃ q : ℚ, ∃ j : Fin (J + 1),
      |((pt t q : ℝ≥0) : ℝ) - pt t (gq J j)| ≤ t / J ∧
      PowerOfDUniversality.Fluid.l1dist (x (pt t q)) (x s) < θ ∧
      PowerOfDUniversality.Fluid.l1dist (y (pt t q)) (y s) < θ := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rcases eq_or_lt_of_le hs.2 with hst | hst
  · -- `s = t`: take `q = 1` and the last grid point
    refine ⟨1, ⟨J, by omega⟩, ?_, ?_, ?_⟩
    · rw [pt_eq ht 1 (by norm_num) (by norm_num), pt_gq ht J J hJ le_rfl]
      have : (J : ℝ) * t / J = t := by field_simp
      rw [this, Rat.cast_one, one_mul, sub_self, abs_zero]; exact div_nonneg ht hJ'.le
    · rw [pt_eq ht 1 (by norm_num) (by norm_num)]; simp [hst, PowerOfDUniversality.Fluid.l1dist, hθ]
    · rw [pt_eq ht 1 (by norm_num) (by norm_num)]; simp [hst, PowerOfDUniversality.Fluid.l1dist, hθ]
  · have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
    set j := ⌊s * J / t⌋₊ with hjdef
    have hjle : (j : ℝ) ≤ s * J / t := Nat.floor_le (div_nonneg (mul_nonneg hs.1 hJ'.le) ht)
    have hjlt : s * J / t < j + 1 := Nat.lt_floor_add_one _
    have hjJ : j < J := by
      have : s * J / t < J := by rw [div_lt_iff₀ htpos]; nlinarith
      exact_mod_cast (lt_of_le_of_lt hjle this)
    have hgj : (j : ℝ) * t / J ≤ s := by
      rw [div_le_iff₀ hJ']; rw [le_div_iff₀ htpos] at hjle; linarith
    have hgj1 : s < ((j : ℝ) + 1) * t / J := by
      rw [lt_div_iff₀ hJ']; rw [div_lt_iff₀ htpos] at hjlt; linarith
    -- right-continuity neighbourhoods
    have hex : ∀ᶠ s' in 𝓝[≥] s, PowerOfDUniversality.Fluid.l1dist (x s') (x s) < θ ∧
        PowerOfDUniversality.Fluid.l1dist (y s') (y s) < θ :=
      ((hx s hs.1).eventually (eventually_lt_nhds hθ)).and
        ((hy s hs.1).eventually (eventually_lt_nhds hθ))
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hex
    set v := min u (min (((j : ℝ) + 1) * t / J) t)
    have hsv : s < v := lt_min hu (lt_min hgj1 hst)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s / t < v / t from div_lt_div_of_pos_right hsv htpos)
    have hq0 : (0 : ℝ) ≤ q := le_trans (div_nonneg hs.1 ht) hq1.le
    have hvt : v ≤ t := le_trans (min_le_right _ _) (min_le_right _ _)
    have hq1' : (q : ℝ) ≤ 1 := by
      have : v / t ≤ 1 := by rw [div_le_one htpos]; exact hvt
      linarith
    have hr : ((pt t q : ℝ≥0) : ℝ) = q * t := pt_eq ht q hq0 hq1'
    have hsr : s < q * t := by rw [div_lt_iff₀ htpos] at hq1; linarith
    have hrv : q * t < v := by rw [lt_div_iff₀ htpos] at hq2; linarith
    have hmem := hsub ⟨hsr.le, lt_of_lt_of_le hrv (min_le_left _ _)⟩
    refine ⟨q, ⟨j, by omega⟩, ?_, ?_, ?_⟩
    · rw [hr, pt_gq ht J j hJ hjJ.le]
      have h2 : q * t < ((j : ℝ) + 1) * t / J :=
        lt_of_lt_of_le hrv (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [abs_le]; constructor
      · have : (j : ℝ) * t / J ≤ q * t := hgj.trans hsr.le
        have : 0 ≤ t / J := by positivity
        linarith
      · have : ((j : ℝ) + 1) * t / J = j * t / J + t / J := by ring
        linarith
    · rw [hr]; exact hmem.1
    · rw [hr]; exact hmem.2

/-- The pathwise reduction: the uniform distance on `[0, t]` is controlled by the grid values,
the oscillations and the tails over the countable time set. -/
lemma path_bound (K : ℕ) (t : ℝ) (ht : 0 ≤ t) (J : ℕ) (hJ : 1 ≤ J) (x y : ℝ → ℕ → ℝ)
    (hx : ∀ s, 0 ≤ s → Tendsto (fun s' => PowerOfDUniversality.Fluid.l1dist (x s') (x s))
      (𝓝[≥] s) (𝓝 0))
    (hy : ∀ s, 0 ≤ s → Tendsto (fun s' => PowerOfDUniversality.Fluid.l1dist (y s') (y s))
      (𝓝[≥] s) (𝓝 0))
    (hsx : ∀ s, 0 ≤ s → Summable (x s)) (hsy : ∀ s, 0 ≤ s → Summable (y s))
    (hord : ∀ s ∈ Icc 0 t, ∀ m : ℕ, 0 ≤ ∑' i, (if m ≤ i then x s i - y s i else 0)) :
    PowerOfDUniversality.Fluid.supDistL1 x y t ≤
      2 * (Gmax K t J (fun r : ℝ≥0 => x r) (fun r : ℝ≥0 => y r) +
        Osc K t (t / J) (fun r : ℝ≥0 => x r) + Osc K t (t / J) (fun r : ℝ≥0 => y r)) +
      (4 * K + 2 : ℝ≥0∞) * (TS K t (fun r : ℝ≥0 => x r) + TS K t (fun r : ℝ≥0 => y r)) := by
  unfold PowerOfDUniversality.Fluid.supDistL1
  refine iSup₂_le fun s hs => ?_
  obtain ⟨hl1, -⟩ := state_bound K (x s) (y s) (hsx s hs.1) (hsy s hs.1) (hord s hs)
  refine hl1.trans ?_
  have hK1 : (0 : ℝ≥0∞) < 2 * (K + 1) := by positivity
  have hK1' : (2 * (K + 1) : ℝ≥0∞) ≠ ⊤ := by simp [ENNReal.mul_eq_top]
  have ha : ENNReal.ofReal (Fz K (x s) - Fz K (y s)) ≤
      Gmax K t J (fun r : ℝ≥0 => x r) (fun r : ℝ≥0 => y r) +
        Osc K t (t / J) (fun r : ℝ≥0 => x r) + Osc K t (t / J) (fun r : ℝ≥0 => y r) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set θ : ℝ≥0∞ := (ε : ℝ≥0∞) / (2 * (K + 1)) with hθdef
    have hθ : 0 < θ := ENNReal.div_pos (by exact_mod_cast hε.ne') hK1'
    obtain ⟨q, j, hdist, hxq, hyq⟩ := approx t ht J hJ x y hx hy s hs θ hθ
    set r := pt t q
    set g := pt t (gq J j)
    have hreal : Fz K (x s) - Fz K (y s) ≤ (Fz K (x g) - Fz K (y g)) +
        |Fz K (x r) - Fz K (x g)| + |Fz K (y r) - Fz K (y g)| +
        (|Fz K (x s) - Fz K (x r)| + |Fz K (y s) - Fz K (y r)|) := by
      have := le_abs_self (Fz K (x r) - Fz K (x g))
      have := le_abs_self (Fz K (y g) - Fz K (y r))
      have := le_abs_self (Fz K (x s) - Fz K (x r))
      have := le_abs_self (Fz K (y r) - Fz K (y s))
      rw [abs_sub_comm (Fz K (y g))] at *
      rw [abs_sub_comm (Fz K (y r)) (Fz K (y s))] at *
      linarith
    have hG : ENNReal.ofReal (Fz K (x g) - Fz K (y g)) ≤
        Gmax K t J (fun r : ℝ≥0 => x r) (fun r : ℝ≥0 => y r) :=
      le_iSup (fun j : Fin (J + 1) => ENNReal.ofReal (Fz K (x (pt t (gq J j))) -
        Fz K (y (pt t (gq J j))))) j
    have hOx : ENNReal.ofReal |Fz K (x r) - Fz K (x g)| ≤ Osc K t (t / J) (fun r : ℝ≥0 => x r) := by
      refine le_trans ?_ (le_iSup _ q)
      refine le_trans ?_ (le_iSup _ (gq J j))
      rw [if_pos hdist]
    have hOy : ENNReal.ofReal |Fz K (y r) - Fz K (y g)| ≤ Osc K t (t / J) (fun r : ℝ≥0 => y r) := by
      refine le_trans ?_ (le_iSup _ q)
      refine le_trans ?_ (le_iSup _ (gq J j))
      rw [if_pos hdist]
    have hLx : ENNReal.ofReal |Fz K (x s) - Fz K (x r)| ≤ (K + 1 : ℝ≥0∞) * θ := by
      refine (Fz_lip K _ _).trans ?_
      rw [l1dist_comm]; gcongr
    have hLy : ENNReal.ofReal |Fz K (y s) - Fz K (y r)| ≤ (K + 1 : ℝ≥0∞) * θ := by
      refine (Fz_lip K _ _).trans ?_
      rw [l1dist_comm]; gcongr
    have hsmall : (K + 1 : ℝ≥0∞) * θ + (K + 1 : ℝ≥0∞) * θ ≤ ε := by
      rw [← two_mul, ← mul_assoc, hθdef]
      exact ENNReal.mul_div_le
    calc ENNReal.ofReal (Fz K (x s) - Fz K (y s))
        ≤ ENNReal.ofReal ((Fz K (x g) - Fz K (y g)) +
          |Fz K (x r) - Fz K (x g)| + |Fz K (y r) - Fz K (y g)| +
          (|Fz K (x s) - Fz K (x r)| + |Fz K (y s) - Fz K (y r)|)) := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (Fz K (x g) - Fz K (y g)) +
          ENNReal.ofReal |Fz K (x r) - Fz K (x g)| + ENNReal.ofReal |Fz K (y r) - Fz K (y g)| +
          (ENNReal.ofReal |Fz K (x s) - Fz K (x r)| + ENNReal.ofReal |Fz K (y s) - Fz K (y r)|) := by
          refine ENNReal.ofReal_add_le.trans ?_
          gcongr
          · refine ENNReal.ofReal_add_le.trans ?_
            gcongr
            exact ENNReal.ofReal_add_le
          · exact ENNReal.ofReal_add_le
      _ ≤ _ := by
          gcongr
          exact (add_le_add hLx hLy).trans hsmall
  have hb : ∀ (z : ℝ → ℕ → ℝ)
      (hz : ∀ s, 0 ≤ s → Tendsto (fun s' => PowerOfDUniversality.Fluid.l1dist (z s') (z s))
        (𝓝[≥] s) (𝓝 0)), tailE K (z s) ≤ TS K t (fun r : ℝ≥0 => z r) := by
    intro z hz
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨q, -, -, hzq, -⟩ := approx t ht J hJ z z hz hz s hs ε (by exact_mod_cast hε)
    refine (tailE_le K (z s) (z (pt t q))).trans ?_
    rw [l1dist_comm]
    gcongr
    exact le_iSup (fun q : ℚ => tailE K (z (pt t q))) q
  gcongr
  · exact hb x hx
  · exact hb y hy

/-! ### Probability tools -/

/-- If almost every point eventually leaves the sets `A j`, their measures tend to `0`. -/
lemma tendsto_measure_of_ae_eventually {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A : ℕ → Set α) (hA : ∀ j, NullMeasurableSet (A j) μ)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ A j) :
    Tendsto (fun j => μ (A j)) atTop (𝓝 0) := by
  set B : ℕ → Set α := fun j => ⋃ i, ⋃ (_ : j ≤ i), A i with hBdef
  have hB : ∀ j, NullMeasurableSet (B j) μ := fun j =>
    NullMeasurableSet.iUnion fun i => NullMeasurableSet.iUnion fun _ => hA i
  have hanti : Antitone B := fun j j' hjj' ω hω => by
    simp only [hBdef, mem_iUnion] at hω ⊢
    obtain ⟨i, hi, hmem⟩ := hω
    exact ⟨i, hjj'.trans hi, hmem⟩
  have h0 : μ (⋂ j, B j) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω hmem
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    have := mem_iInter.mp hmem N
    simp only [hBdef, mem_iUnion] at this
    obtain ⟨i, hi, hmem'⟩ := this
    exact hN i hi hmem'
  have hlim := tendsto_measure_iInter_atTop hB hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    (fun j => measure_mono ?_)
  intro ω hω
  simp only [hBdef, mem_iUnion]
  exact ⟨j, le_rfl, hω⟩

/-- Version with eventual null-measurability. -/
lemma tendsto_measure_of_ae_eventually' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A : ℕ → Set α) (hA : ∀ᶠ j in atTop, NullMeasurableSet (A j) μ)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ A j) :
    Tendsto (fun j => μ (A j)) atTop (𝓝 0) := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hA
  rw [← tendsto_add_atTop_iff_nat N0]
  refine tendsto_measure_of_ae_eventually μ (fun j => A (j + N0)) (fun j => hN0 _ (by omega)) ?_
  filter_upwards [h] with ω hω
  exact (tendsto_add_atTop_nat N0).eventually hω

lemma tendsto_zero_of_real (f : ℕ → ℝ≥0∞)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, f N ≤ ENNReal.ofReal δ) :
    Tendsto f atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  exact (h r (ENNReal.ofReal_pos.mp hr0)).mono fun N hN => hN.trans hrε.le

/-! ### Clamping -/

/-- The clamp `x ↦ max (-R) (min x R)`. -/
noncomputable def clampR (R x : ℝ) : ℝ := max (-R) (min x R)

lemma continuous_clampR (R : ℝ) : Continuous (clampR R) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clampR_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  unfold clampR
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clampR_mono (R : ℝ) : Monotone (clampR R) := fun a b h =>
  max_le_max le_rfl (min_le_min h le_rfl)

lemma clampR_sub_le (R x y : ℝ) : clampR R y - clampR R x ≤ |y - x| := by
  unfold clampR
  have h1 := abs_max_sub_max_le_abs (min y R) (min x R) (-R)
  have h2 := abs_min_sub_min_le_max y R x R
  simp only [sub_self, abs_zero] at h2
  rw [max_comm (-R) (min y R), max_comm (-R) (min x R)]
  have h3 := le_abs_self (max (min y R) (-R) - max (min x R) (-R))
  have h4 : max |y - x| 0 = |y - x| := max_eq_left (abs_nonneg _)
  rw [h4] at h2
  linarith

lemma clampR_low (R θ u v : ℝ) (h : v - u ≤ θ) (hθ : 0 ≤ θ) :
    -θ ≤ clampR R u - clampR R v := by
  rcases le_total v u with huv | huv
  · have := clampR_mono R huv; linarith
  · have := clampR_sub_le R u v
    rw [abs_of_nonneg (by linarith)] at this
    linarith

lemma clampR_event {R η u v : ℝ} (hη : 0 < η) (hv : |v| < R) (h : η ≤ u - v) :
    η ≤ clampR (R + η) u - clampR (R + η) v := by
  rw [abs_lt] at hv
  have hcv : clampR (R + η) v = v := by
    unfold clampR
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hcu : v + η ≤ clampR (R + η) u := by
    unfold clampR
    exact le_max_of_le_right (le_min (by linarith) (by linarith))
  linarith

/-- **Real-variable core.** If `E[c_R(u_N)] − E[c_R(v_N)] → 0` for every clamp `c_R`, the `v_N` are
tight and `v_N ≤ u_N + o_P(1)`, then `u_N − v_N → 0` in probability from above. -/
lemma close_of_clamp {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (u v : ∀ N, Ω N → ℝ) (hP : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    (hu : ∀ᶠ N in atTop, AEMeasurable (u N) (P N)) (hv : ∀ᶠ N in atTop, AEMeasurable (v N) (P N))
    (hconv : ∀ R : ℝ, 0 ≤ R → Tendsto (fun N => (∫ ω, clampR R (u N ω) ∂(P N)) -
      ∫ ω, clampR R (v N ω) ∂(P N)) atTop (𝓝 0))
    (htight : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ N in atTop, P N {ω | R ≤ |v N ω|} ≤ ENNReal.ofReal δ)
    (hord : ∀ θ : ℝ, 0 < θ → Tendsto (fun N => P N {ω | θ < v N ω - u N ω}) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun N => P N {ω | η ≤ u N ω - v N ω}) atTop (𝓝 0) := by
  refine tendsto_zero_of_real _ fun δ hδ => ?_
  obtain ⟨R, hR0, hR⟩ := htight (δ / 2) (by positivity)
  set R' := R + η with hR'
  have hR'0 : 0 ≤ R' := by linarith
  set θ := η * δ / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  have h1 : ∀ᶠ N in atTop, (∫ ω, clampR R' (u N ω) ∂(P N)) -
      ∫ ω, clampR R' (v N ω) ∂(P N) < η * δ / 8 :=
    (hconv R' hR'0) (Iio_mem_nhds (by positivity))
  have h2 : ∀ᶠ N in atTop, P N {ω | θ < v N ω - u N ω} <
      ENNReal.ofReal (η * δ / (8 * (R' + 1))) :=
    (hord θ hθ0) (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  filter_upwards [hP, hu, hv, h1, h2, hR] with N hPN huN hvN h1N h2N hRN
  have := hPN
  set D : Ω N → ℝ := fun ω => clampR R' (u N ω) - clampR R' (v N ω) with hD
  have hDm : AEStronglyMeasurable D (P N) :=
    (((continuous_clampR R').measurable.comp_aemeasurable huN).sub
      ((continuous_clampR R').measurable.comp_aemeasurable hvN)).aestronglyMeasurable
  have hcu : Integrable (fun ω => clampR R' (u N ω)) (P N) :=
    Integrable.of_bound ((continuous_clampR R').measurable.comp_aemeasurable huN).aestronglyMeasurable
      R' (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact clampR_abs hR'0 _)
  have hcv : Integrable (fun ω => clampR R' (v N ω)) (P N) :=
    Integrable.of_bound ((continuous_clampR R').measurable.comp_aemeasurable hvN).aestronglyMeasurable
      R' (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact clampR_abs hR'0 _)
  set B := {ω | θ < v N ω - u N ω}
  set B' := toMeasurable (P N) B
  have hB' : MeasurableSet B' := measurableSet_toMeasurable _ _
  set F : Ω N → ℝ := fun ω => D ω + θ + B'.indicator (fun _ => 2 * R') ω with hF
  have hF0 : ∀ ω, 0 ≤ F ω := by
    intro ω
    simp only [hF, hD]
    have hb := clampR_abs hR'0 (u N ω)
    have hb' := clampR_abs hR'0 (v N ω)
    rw [abs_le] at hb hb'
    by_cases hω : ω ∈ B'
    · rw [indicator_of_mem hω]; linarith
    · rw [indicator_of_notMem hω]
      have : ω ∉ B := fun h => hω (subset_toMeasurable _ _ h)
      simp only [B, mem_setOf_eq, not_lt] at this
      have := clampR_low R' θ (u N ω) (v N ω) this hθ0.le
      linarith
  have hFi : Integrable F (P N) :=
    ((hcu.sub hcv).add (integrable_const θ)).add ((integrable_const (2 * R')).indicator hB')
  have hFint : ∫ ω, F ω ∂(P N) = ((∫ ω, clampR R' (u N ω) ∂(P N)) -
      ∫ ω, clampR R' (v N ω) ∂(P N)) + θ + (P N).real B * (2 * R') := by
    simp only [hF, hD]
    have hi0 : Integrable (fun ω => clampR R' (u N ω) - clampR R' (v N ω)) (P N) := hcu.sub hcv
    have hi1 : Integrable (fun ω => clampR R' (u N ω) - clampR R' (v N ω) + θ) (P N) :=
      hi0.add (integrable_const θ)
    have hi2 : Integrable (fun ω => B'.indicator (fun _ => 2 * R') ω) (P N) :=
      (integrable_const (2 * R')).indicator hB'
    rw [integral_add hi1 hi2, integral_add hi0 (integrable_const θ),
      integral_sub hcu hcv, integral_indicator hB', setIntegral_const, integral_const]
    simp only [measureReal_def, B', measure_toMeasurable, smul_eq_mul, measure_univ,
      ENNReal.toReal_one, one_mul]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF0) hFi η
  rw [hFint] at hMarkov
  have hBr : (P N).real B ≤ η * δ / (8 * (R' + 1)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2N.le
  have hBr' : (P N).real B * (2 * R') ≤ η * δ / 4 := by
    have h0 : 0 ≤ (P N).real B := measureReal_nonneg
    calc (P N).real B * (2 * R') ≤ η * δ / (8 * (R' + 1)) * (2 * (R' + 1)) := by
          gcongr; linarith
      _ = η * δ / 4 := by field_simp; ring
  have hA : (P N).real {ω | η ≤ F ω} ≤ δ / 2 := by
    have : η * (P N).real {ω | η ≤ F ω} ≤ η * (δ / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hη
  have hsub : {ω | η ≤ u N ω - v N ω} ⊆ {ω | R ≤ |v N ω|} ∪ {ω | η ≤ F ω} := by
    intro ω hω
    by_cases hvω : R ≤ |v N ω|
    · exact Or.inl hvω
    · right
      have := clampR_event hη (not_le.mp hvω) hω
      simp only [mem_setOf_eq, hF, hD]
      have : 0 ≤ B'.indicator (fun _ => 2 * R') ω := indicator_nonneg (fun _ _ => by linarith) _
      linarith
  calc P N {ω | η ≤ u N ω - v N ω} ≤ P N {ω | R ≤ |v N ω|} + P N {ω | η ≤ F ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        gcongr
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hA
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-! ### Coupling-space estimates -/

lemma l1_le_supDist (x y : ℝ → ℕ → ℝ) (t r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ t) :
    PowerOfDUniversality.Fluid.l1dist (x r) (y r) ≤ PowerOfDUniversality.Fluid.supDistL1 x y t :=
  le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) => PowerOfDUniversality.Fluid.l1dist (x s) (y s))
    r ⟨h0, hr⟩

lemma l1_pt_le (x y : ℝ → ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (q : ℚ) :
    PowerOfDUniversality.Fluid.l1dist (x (pt t q)) (y (pt t q)) ≤
      PowerOfDUniversality.Fluid.supDistL1 x y t :=
  l1_le_supDist x y t _ (pt_mem ht q).1 (pt_mem ht q).2

lemma TS_le_add (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ → ℕ → ℝ) :
    TS K t (fun r : ℝ≥0 => x r) ≤
      TS K t (fun r : ℝ≥0 => y r) + PowerOfDUniversality.Fluid.supDistL1 x y t := by
  refine iSup_le fun q => (tailE_le K _ (y (pt t q))).trans ?_
  gcongr
  · exact le_iSup (fun q : ℚ => tailE K (y (pt t q))) q
  · exact l1_pt_le x y ht q

lemma Fz_diff_le (K : ℕ) (a b c d : ℕ → ℝ) :
    ENNReal.ofReal |Fz K a - Fz K b| ≤ ENNReal.ofReal |Fz K c - Fz K d| +
      (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.l1dist a c +
      (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.l1dist b d := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (Fz_lip K a c)) (Fz_lip K b d))
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have := abs_sub_le (Fz K a - Fz K b) (Fz K c - Fz K d) 0
  calc |Fz K a - Fz K b| ≤ |Fz K c - Fz K d| + |(Fz K a - Fz K c) - (Fz K b - Fz K d)| := by
        have h := abs_sub_abs_le_abs_sub (Fz K a - Fz K b) (Fz K c - Fz K d)
        have : (Fz K a - Fz K b) - (Fz K c - Fz K d) = (Fz K a - Fz K c) - (Fz K b - Fz K d) := by
          ring
        rw [this] at h; linarith
    _ ≤ _ := by have := abs_sub (Fz K a - Fz K c) (Fz K b - Fz K d); linarith

lemma Osc_le_add (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (δ : ℝ) (x y : ℝ → ℕ → ℝ) :
    Osc K t δ (fun r : ℝ≥0 => x r) ≤ Osc K t δ (fun r : ℝ≥0 => y r) +
      2 * (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.supDistL1 x y t := by
  refine iSup_le fun q => iSup_le fun q' => ?_
  split_ifs with hqq
  · refine (Fz_diff_le K _ _ (y (pt t q)) (y (pt t q'))).trans ?_
    calc _ ≤ ENNReal.ofReal |Fz K (y (pt t q)) - Fz K (y (pt t q'))| +
          (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.supDistL1 x y t +
          (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.supDistL1 x y t := by
          gcongr
          · exact l1_pt_le x y ht q
          · exact l1_pt_le x y ht q'
      _ ≤ _ := by
          rw [add_assoc, ← two_mul, ← mul_assoc]
          gcongr
          refine le_trans ?_ (le_iSup _ q)
          refine le_trans ?_ (le_iSup _ q')
          rw [if_pos hqq]
  · exact bot_le

/-- The fixed-time functional is Lipschitz in the uniform distance. -/
lemma Fz_time_le (K : ℕ) (x y : ℝ → ℕ → ℝ) (g : ℝ≥0) :
    ENNReal.ofReal |Fz K (x g) - Fz K (y g)| ≤
      (K + 1 : ℝ≥0∞) * PowerOfDUniversality.Fluid.supDistL1 x y g := by
  refine (Fz_lip K _ _).trans ?_
  gcongr
  exact l1_le_supDist x y g g g.2 le_rfl

lemma tendsto_real_of_ennreal {a : ℕ → ℝ} {b : ℝ} {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ n, ENNReal.ofReal |a n - b| ≤ f n) : Tendsto a atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  refine ⟨N, fun n hn => ?_⟩
  have := (h n).trans_lt (hN n hn)
  rw [ENNReal.ofReal_lt_ofReal_iff hε] at this
  rwa [Real.dist_eq]

/-- Along the coupling, the fixed-time functional converges almost surely. -/
lemma Fz_conv (K : ℕ) (x : ℕ → ℝ → ℕ → ℝ) (y : ℝ → ℕ → ℝ) (g : ℝ≥0)
    (h : Tendsto (fun n => PowerOfDUniversality.Fluid.supDistL1 (x n) y g) atTop (𝓝 0)) :
    Tendsto (fun n => Fz K (x n g)) atTop (𝓝 (Fz K (y g))) := by
  refine tendsto_real_of_ennreal (f := fun n => (K + 1 : ℝ≥0∞) *
    PowerOfDUniversality.Fluid.supDistL1 (x n) y g) ?_ fun n => Fz_time_le K (x n) y g
  have := ENNReal.Tendsto.const_mul h (Or.inr (by simp : (K + 1 : ℝ≥0∞) ≠ ⊤))
  simpa using this

/-- A solution of (2.4) has no tail mass above level `k`. -/
lemma TS_solves (β : ℝ) (k : ℕ) (w : ℝ → ℝ) (x : Fin k → ℝ) (Q : ℝ → ℕ → ℝ) (U : ℝ → ℝ)
    (h : Solves24 β k w x Q U) {t : ℝ} (ht : 0 ≤ t) :
    TS (k + 1) t (fun r : ℝ≥0 => Q r) = 0 := by
  refine le_antisymm (iSup_le fun q => ?_) bot_le
  unfold tailE
  refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun i => ?_)
  split_ifs with hi
  · dsimp only
    rw [(h.1 _ (NNReal.coe_nonneg (pt t q))).2 i hi]; simp
  · rfl

/-- **Tails vanish in probability** along a sequence converging to (2.4). -/
lemma ts_small (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (Z : ∀ N, Ω N → ℝ → ℕ → ℝ) (hZ : HasDiffusionLimit24 β k ν P Z)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ≥0∞) (hθ : 0 < θ) :
    Tendsto (fun j => P j {ω | θ ≤ TS (k + 1) t (fun r : ℝ≥0 => Z j ω r)}) atTop (𝓝 0) := by
  obtain ⟨Ω', _, P', W, ξ, Qlim, U, hlim, Ω'', _, P'', Y, Ylim, hP'', hYid, hYlimid, hYc, hconv⟩ :=
    hZ
  have := hP''
  have hS : MeasurableSet {x : ℝ≥0 → ℕ → ℝ | θ ≤ TS (k + 1) t x} :=
    measurableSet_le measurable_const (measurable_TS _ _)
  have h0 : ∀ᵐ ω ∂P'', TS (k + 1) t (fun r : ℝ≥0 => Ylim ω r) = 0 := by
    have hS0 : MeasurableSet {x : ℝ≥0 → ℕ → ℝ | TS (k + 1) t x = 0} :=
      measurable_TS _ _ (measurableSet_singleton 0)
    have e := hYlimid.measure_mem_eq hS0.compl
    have hQ : ∀ᵐ ω ∂P', TS (k + 1) t (fun r : ℝ≥0 => Qlim ω r) = 0 := by
      filter_upwards [hlim.2.2.2.2.2] with ω hω
      exact TS_solves β k _ _ _ _ hω ht
    rw [ae_iff] at hQ ⊢
    exact e.trans hQ
  have hev : ∀ᵐ ω ∂P'', ∀ᶠ j in atTop, ω ∉ {ω | θ ≤ TS (k + 1) t (fun r : ℝ≥0 => Y j ω r)} := by
    filter_upwards [h0, hconv] with ω h0ω hcω
    filter_upwards [(hcω t ht) (Iio_mem_nhds hθ)] with j hj hmem
    have := (TS_le_add (k + 1) ht (Y j ω) (Ylim ω)).trans_lt (by rw [h0ω, zero_add]; exact hj)
    exact absurd hmem (not_le.mpr this)
  have hlimY := tendsto_measure_of_ae_eventually' P'' _
    (hYid.mono fun j hj => hj.aemeasurable_fst.nullMeasurableSet_preimage hS) hev
  refine hlimY.congr' ?_
  filter_upwards [hYid] with j hj
  exact hj.measure_mem_eq hS

lemma Fz_continuousOn (K : ℕ) (Q : ℝ → ℕ → ℝ) (h : ∀ i, ContinuousOn (fun s => Q s i) (Ici 0)) :
    ContinuousOn (fun s => Fz K (Q s)) (Ici 0) := by
  unfold Fz
  exact continuousOn_finset_sum _ fun m _ => continuousOn_finset_sum _ fun j _ => h j

/-- A path whose `Fz` is continuous has small oscillation on fine grids. -/
lemma Osc_cont_small (K : ℕ) (Q : ℝ → ℕ → ℝ) (h : ∀ i, ContinuousOn (fun s => Q s i) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, Osc K t (t / J) (fun r : ℝ≥0 => Q r) ≤ ENNReal.ofReal η := by
  have hc : ContinuousOn (fun s => Fz K (Q s)) (Icc 0 t) :=
    (Fz_continuousOn K Q h).mono Icc_subset_Ici_self
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc η hη
  have hJ : ∀ᶠ J : ℕ in atTop, t / J < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat t) (Iio_mem_nhds hδ)
  filter_upwards [hJ] with J hJ
  refine iSup_le fun q => iSup_le fun q' => ?_
  split_ifs with hqq
  · apply ENNReal.ofReal_le_ofReal
    have := hδ' _ (pt_mem ht q) _ (pt_mem ht q') (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  · exact bot_le

/-- **Oscillations are uniformly small in probability on fine grids.** -/
lemma osc_small (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (Z : ∀ N, Ω N → ℝ → ℕ → ℝ) (hZ : HasDiffusionLimit24 β k ν P Z)
    {t : ℝ} (ht : 0 ≤ t) (η : ℝ) (hη : 0 < η) (ε' : ℝ≥0∞) (hε' : 0 < ε') :
    ∃ J0 : ℕ, ∀ J ≥ J0, ∀ᶠ j in atTop, P j {ω | ENNReal.ofReal η ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Z j ω r)} ≤ ε' := by
  obtain ⟨Ω', _, P', W, ξ, Qlim, U, hlim, Ω'', _, P'', Y, Ylim, hP'', hYid, hYlimid, hYc, hconv⟩ :=
    hZ
  have := hP''
  have := hlim.1
  have hS1 : ∀ J : ℕ, MeasurableSet {x : ℝ≥0 → ℕ → ℝ | ENNReal.ofReal η ≤ Osc (k + 1) t (t / J) x} :=
    fun J => measurableSet_le measurable_const (measurable_Osc _ _ _)
  have hS2 : ∀ J : ℕ, MeasurableSet
      {x : ℝ≥0 → ℕ → ℝ | ENNReal.ofReal (η / 2) ≤ Osc (k + 1) t (t / J) x} :=
    fun J => measurableSet_le measurable_const (measurable_Osc _ _ _)
  have hQae : ∀ᵐ ω ∂P', ∀ᶠ J : ℕ in atTop,
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Qlim ω r) ≤ ENNReal.ofReal (η / 4) := by
    filter_upwards [hlim.2.2.2.2.2, hlim.2.1.cont] with ω hω hW
    have hw : ContinuousOn (fun s : ℝ => W s.toNNReal ω) (Ici 0) :=
      (hW.comp continuous_real_toNNReal).continuousOn
    exact Osc_cont_small (k + 1) (Qlim ω) (solves24_continuous β k _ _ _ _ hω hw).1 ht (η / 4)
      (by positivity)
  have hP'J : Tendsto (fun J : ℕ => P' {ω | ENNReal.ofReal (η / 2) ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Qlim ω r)}) atTop (𝓝 0) := by
    refine tendsto_measure_of_ae_eventually P' _
      (fun J => hYlimid.aemeasurable_snd.nullMeasurableSet_preimage (hS2 J)) ?_
    filter_upwards [hQae] with ω hω
    filter_upwards [hω] with J hJ hmem
    have := (show ENNReal.ofReal (η / 2) ≤ _ from hmem).trans hJ
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp (hP'J.eventually
    (eventually_le_nhds (ENNReal.half_pos hε'.ne')))
  refine ⟨J0, fun J hJ => ?_⟩
  have hPJ'' : P'' {ω | ENNReal.ofReal (η / 2) ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Ylim ω r)} ≤ ε' / 2 :=
    (hYlimid.measure_mem_eq (hS2 J)).trans_le (hJ0 J hJ)
  set A : ℕ → Set Ω'' := fun j => {ω | ENNReal.ofReal η ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Y j ω r)} \ {ω | ENNReal.ofReal (η / 2) ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Ylim ω r)} with hAdef
  have hA : Tendsto (fun j => P'' (A j)) atTop (𝓝 0) := by
    refine tendsto_measure_of_ae_eventually' P'' A (hYid.mono fun j hj =>
      (hj.aemeasurable_fst.nullMeasurableSet_preimage (hS1 J)).diff
        (hYlimid.aemeasurable_fst.nullMeasurableSet_preimage (hS2 J))) ?_
    filter_upwards [hconv] with ω hcω
    have hsd : Tendsto (fun j => 2 * ((k + 1 : ℕ) + 1 : ℝ≥0∞) *
        PowerOfDUniversality.Fluid.supDistL1 (Y j ω) (Ylim ω) t) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (hcω t ht)
        (Or.inr (ENNReal.mul_ne_top (by simp) (by simp) : (2 * ((k + 1 : ℕ) + 1) : ℝ≥0∞) ≠ ⊤))
      simpa using this
    filter_upwards [hsd (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η / 2)))]
      with j hj hmem
    obtain ⟨h1, h2⟩ := hmem
    simp only [mem_setOf_eq, not_le] at h1 h2
    have := (Osc_le_add (k + 1) ht (t / J) (Y j ω) (Ylim ω)).trans_lt
      (ENNReal.add_lt_add h2 hj)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
    exact absurd h1 (not_le.mpr this)
  filter_upwards [hYid, hA.eventually (eventually_le_nhds (ENNReal.half_pos hε'.ne'))]
    with j hj hAj
  calc P j {ω | ENNReal.ofReal η ≤ Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Z j ω r)}
      = P'' {ω | ENNReal.ofReal η ≤ Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Y j ω r)} :=
        (hj.measure_mem_eq (hS1 J)).symm
    _ ≤ P'' ({ω | ENNReal.ofReal (η / 2) ≤
          Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Ylim ω r)} ∪ A j) := by
        refine measure_mono fun ω hω => ?_
        by_cases h : ω ∈ {ω | ENNReal.ofReal (η / 2) ≤
            Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Ylim ω r)}
        · exact Or.inl h
        · exact Or.inr ⟨hω, h⟩
    _ ≤ ε' / 2 + ε' / 2 := (measure_union_le _ _).trans (add_le_add hPJ'' hAj)
    _ = ε' := ENNReal.add_halves ε'

/-- **Convergence of clamped means** at a fixed time. -/
lemma clamp_conv (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (Z : ∀ N, Ω N → ℝ → ℕ → ℝ) (hZ : HasDiffusionLimit24 β k ν P Z)
    (g : ℝ≥0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ L : ℝ, Tendsto (fun j => ∫ ω, clampR R (Fz (k + 1) (Z j ω g)) ∂(P j)) atTop (𝓝 L) := by
  obtain ⟨Ω', _, P', W, ξ, Qlim, U, hlim, Ω'', _, P'', Y, Ylim, hP'', hYid, hYlimid, hYc, hconv⟩ :=
    hZ
  have := hP''
  set u : (ℝ≥0 → ℕ → ℝ) → ℝ := fun x => clampR R (Fz (k + 1) (x g)) with hu
  have hum : Measurable u :=
    (continuous_clampR R).measurable.comp ((measurable_Fz _).comp (measurable_pi_apply g))
  refine ⟨∫ ω, u (fun r : ℝ≥0 => Ylim ω r) ∂P'', ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hYid
  rw [← tendsto_add_atTop_iff_nat N0]
  have heq : ∀ m, ∫ ω, u (fun r : ℝ≥0 => Y (m + N0) ω r) ∂P'' =
      ∫ ω, clampR R (Fz (k + 1) (Z (m + N0) ω g)) ∂(P (m + N0)) := fun m =>
    ((hN0 (m + N0) (by omega)).comp hum).integral_eq
  refine Tendsto.congr heq ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => R)
    (fun m => (hum.comp_aemeasurable (hN0 (m + N0) (by omega)).aemeasurable_fst).aestronglyMeasurable)
    (integrable_const R)
    (fun m => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact clampR_abs hR _) ?_
  filter_upwards [hconv] with ω hcω
  have := Fz_conv (k + 1) (fun m => Y (m + N0) ω) (Ylim ω) g
    ((hcω g (NNReal.coe_nonneg g)).comp (tendsto_add_atTop_nat N0))
  exact ((continuous_clampR R).tendsto _).comp this

/-- **Tightness** of the fixed-time functional. -/
lemma fz_tight (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (Z : ∀ N, Ω N → ℝ → ℕ → ℝ) (hZ : HasDiffusionLimit24 β k ν P Z)
    (g : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop,
      P j {ω | R ≤ |Fz (k + 1) (Z j ω g)|} ≤ ENNReal.ofReal δ := by
  obtain ⟨Ω', _, P', W, ξ, Qlim, U, hlim, Ω'', _, P'', Y, Ylim, hP'', hYid, hYlimid, hYc, hconv⟩ :=
    hZ
  have := hP''
  set F : (ℝ≥0 → ℕ → ℝ) → ℝ := fun x => |Fz (k + 1) (x g)| with hFdef
  have hF : Measurable F := ((measurable_Fz _).comp (measurable_pi_apply g)).abs
  have hS : ∀ c : ℝ, MeasurableSet {x | c ≤ F x} := fun c => measurableSet_le measurable_const hF
  have hlimR : Tendsto (fun n : ℕ => P'' {ω | (n : ℝ) ≤ F (fun r : ℝ≥0 => Ylim ω r)}) atTop
      (𝓝 0) := by
    refine tendsto_measure_of_ae_eventually P'' _
      (fun n => hYlimid.aemeasurable_fst.nullMeasurableSet_preimage (hS n))
      (Eventually.of_forall fun ω => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt (F (fun r : ℝ≥0 => Ylim ω r))
    filter_upwards [eventually_ge_atTop n] with m hm hmem
    have : (n : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hlimR.eventually
    (eventually_le_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ))))
  refine ⟨n + 1, by positivity, ?_⟩
  set A : ℕ → Set Ω'' := fun j => {ω | ((n : ℝ) + 1) ≤ F (fun r : ℝ≥0 => Y j ω r)} \
    {ω | (n : ℝ) ≤ F (fun r : ℝ≥0 => Ylim ω r)} with hAdef
  have hA : Tendsto (fun j => P'' (A j)) atTop (𝓝 0) := by
    refine tendsto_measure_of_ae_eventually' P'' A (hYid.mono fun j hj =>
      (hj.aemeasurable_fst.nullMeasurableSet_preimage (hS _)).diff
        (hYlimid.aemeasurable_fst.nullMeasurableSet_preimage (hS _))) ?_
    filter_upwards [hconv] with ω hcω
    have hc := Fz_conv (k + 1) (fun j => Y j ω) (Ylim ω) g (hcω g (NNReal.coe_nonneg g))
    filter_upwards [hc (Metric.ball_mem_nhds _ one_pos)] with j hj hmem
    obtain ⟨h1, h2⟩ := hmem
    simp only [hFdef, mem_setOf_eq, not_le, mem_preimage, Metric.mem_ball, Real.dist_eq] at h1 h2 hj
    have := abs_sub_abs_le_abs_sub (Fz (k + 1) (Y j ω g)) (Fz (k + 1) (Ylim ω g))
    linarith
  filter_upwards [hYid, hA.eventually (eventually_le_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ)))]
    with j hj hAj
  calc P j {ω | (n : ℝ) + 1 ≤ |Fz (k + 1) (Z j ω g)|}
      = P'' {ω | ((n : ℝ) + 1) ≤ F (fun r : ℝ≥0 => Y j ω r)} := (hj.measure_mem_eq (hS _)).symm
    _ ≤ P'' ({ω | (n : ℝ) ≤ F (fun r : ℝ≥0 => Ylim ω r)} ∪ A j) := by
        refine measure_mono fun ω hω => ?_
        by_cases h : ω ∈ {ω | (n : ℝ) ≤ F (fun r : ℝ≥0 => Ylim ω r)}
        · exact Or.inl h
        · exact Or.inr ⟨hω, h⟩
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        (measure_union_le _ _).trans (add_le_add (hn n le_rfl) hAj)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-! ### Assembly -/

lemma final_arith (K : ℕ) (ε : ℝ) (hε : 0 < ε) (a b c d e : ℝ≥0∞)
    (ha : a < ENNReal.ofReal (ε / 12)) (hb : b < ENNReal.ofReal (ε / 12))
    (hc : c < ENNReal.ofReal (ε / 12))
    (hd : d < ENNReal.ofReal (ε / (4 * (4 * K + 2))))
    (he : e < ENNReal.ofReal (ε / (4 * (4 * K + 2)))) :
    2 * (a + b + c) + (4 * K + 2 : ℝ≥0∞) * (d + e) < ENNReal.ofReal ε := by
  have hC : (4 * K + 2 : ℝ≥0∞) = ENNReal.ofReal (4 * K + 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    simp
  have e1 : (2 : ℝ≥0∞) * (ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12) +
      ENNReal.ofReal (ε / 12)) = ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have e2 : (4 * K + 2 : ℝ≥0∞) * (ENNReal.ofReal (ε / (4 * (4 * K + 2))) +
      ENNReal.ofReal (ε / (4 * (4 * K + 2)))) = ENNReal.ofReal (ε / 2) := by
    rw [hC, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  calc 2 * (a + b + c) + (4 * K + 2 : ℝ≥0∞) * (d + e)
      < 2 * (ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12)) +
        (4 * K + 2 : ℝ≥0∞) * (ENNReal.ofReal (ε / (4 * (4 * K + 2))) +
          ENNReal.ofReal (ε / (4 * (4 * K + 2)))) := by
        have hK0 : (4 * K + 2 : ℝ≥0∞) ≠ 0 := by
          intro h
          have := congrArg ENNReal.toReal h
          rw [hC, ENNReal.toReal_ofReal (by positivity)] at this
          simp at this
          linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
        refine ENNReal.add_lt_add (ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top
          (ENNReal.add_lt_add (ENNReal.add_lt_add ha hb) hc))
          (ENNReal.mul_lt_mul_right hK0
            (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (by simp), by simp⟩)
          (ENNReal.add_lt_add hd he))
    _ = ENNReal.ofReal ε := by
        rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma tendsto_two_mul' : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
  tendsto_atTop_mono (fun N => show id N ≤ 2 * N by simp only [id]; omega) tendsto_id

lemma tendsto_two_mul_add_one : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
  tendsto_atTop_mono (fun N => show id N ≤ 2 * N + 1 by simp only [id]; omega) tendsto_id

/-- Eventual properties of the interleaved sequence pass to both subsequences. -/
lemma interleave_ev {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X Y : ∀ N, Ω N → ℝ → ℕ → ℝ) (Pr : ∀ N, Measure (Ω N) → (Ω N → ℝ → ℕ → ℝ) → Prop)
    (h : ∀ᶠ j in atTop, Pr (j / 2) (P (j / 2))
      (fun ω => if j % 2 = 0 then X (j / 2) ω else Y (j / 2) ω)) :
    (∀ᶠ N in atTop, Pr N (P N) (X N)) ∧ (∀ᶠ N in atTop, Pr N (P N) (Y N)) := by
  have key : ∀ j N, j / 2 = N → (Pr (j / 2) (P (j / 2))
      (fun ω => if j % 2 = 0 then X (j / 2) ω else Y (j / 2) ω) ↔
      if j % 2 = 0 then Pr N (P N) (X N) else Pr N (P N) (Y N)) := by
    intro j N hjN
    subst hjN
    by_cases hj : j % 2 = 0
    · simp only [hj, if_true]
    · simp only [hj, if_false]
  constructor
  · refine (tendsto_two_mul'.eventually h).mono fun N hN => ?_
    have := (key (2 * N) N (by omega)).mp hN
    rwa [if_pos (by omega)] at this
  · refine (tendsto_two_mul_add_one.eventually h).mono fun N hN => ?_
    have := (key (2 * N + 1) N (by omega)).mp hN
    rwa [if_neg (by omega)] at this

lemma interleave_tendsto {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X Y : ∀ N, Ω N → ℝ → ℕ → ℝ) {α : Type*} [TopologicalSpace α]
    (F : ∀ N, Measure (Ω N) → (Ω N → ℝ → ℕ → ℝ) → α) (l : α)
    (h : Tendsto (fun j => F (j / 2) (P (j / 2))
      (fun ω => if j % 2 = 0 then X (j / 2) ω else Y (j / 2) ω)) atTop (𝓝 l)) :
    Tendsto (fun N => F N (P N) (X N)) atTop (𝓝 l) ∧
      Tendsto (fun N => F N (P N) (Y N)) atTop (𝓝 l) :=
  ⟨fun s hs => (interleave_ev P X Y (fun N μ Z => F N μ Z ∈ s) (h hs)).1,
    fun s hs => (interleave_ev P X Y (fun N μ Z => F N μ Z ∈ s) (h hs)).2⟩

theorem close_of_ordered_common_limit (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X Y : ∀ N, Ω N → ℝ → ℕ → ℝ)
    (hlim : HasDiffusionLimit24 (Ω := fun j => Ω (j / 2)) β k ν (fun j => P (j / 2))
      (fun j ω => if j % 2 = 0 then X (j / 2) ω else Y (j / 2) ω))
    (hP : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    (hXm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => X N ω t) (P N))
    (hYm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => Y N ω t) (P N))
    (hXc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (X N ω))
    (hYc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (Y N ω))
    (hsum : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), ∀ s : ℝ, Summable (X N ω s) ∧ Summable (Y N ω s))
    (hord : ∀ t : ℝ, 0 ≤ t → Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, ∃ m : ℕ,
      ∑' i, (if m ≤ i then X N ω s i - Y N ω s i else 0) < 0}) atTop (𝓝 0)) :
    CloseInProb P X Y := by
  intro t ht ε hε
  -- bad and unordered sets
  set Bad : ∀ N, Set (Ω N) := fun N => {ω | ¬ (IsCadlagL1 (X N ω) ∧ IsCadlagL1 (Y N ω) ∧
    ∀ s : ℝ, Summable (X N ω s) ∧ Summable (Y N ω s))} with hBaddef
  have hBad : Tendsto (fun N => P N (Bad N)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hXc, hYc, hsum] with N h1 h2 h3
    refine (ae_iff.mp ?_).symm
    filter_upwards [h1, h2, h3] with ω a b c using ⟨a, b, c⟩
  set NO : ∀ N, Set (Ω N) := fun N => {ω | ∃ s ∈ Set.Icc 0 t, ∃ m : ℕ,
      ∑' i, (if m ≤ i then X N ω s i - Y N ω s i else 0) < 0} with hNOdef
  have hNO : Tendsto (fun N => P N (NO N)) atTop (𝓝 0) := hord t ht
  -- tails
  have hTS : ∀ θ : ℝ, 0 < θ →
      Tendsto (fun N => P N {ω | ENNReal.ofReal θ ≤ TS (k + 1) t (fun r : ℝ≥0 => X N ω r)})
        atTop (𝓝 0) ∧
      Tendsto (fun N => P N {ω | ENNReal.ofReal θ ≤ TS (k + 1) t (fun r : ℝ≥0 => Y N ω r)})
        atTop (𝓝 0) := fun θ hθ =>
    interleave_tendsto P X Y
      (fun N μ Z => μ {ω | ENNReal.ofReal θ ≤ TS (k + 1) t (fun r : ℝ≥0 => Z ω r)}) 0
      (ts_small β k ν _ _ hlim ht (ENNReal.ofReal θ) (ENNReal.ofReal_pos.mpr hθ))
  refine ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_
  have hε4 : 0 < ε' / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε'.ne').ne'
  obtain ⟨J0, hJ0⟩ := osc_small β k ν _ _ hlim ht (ε / 12) (by positivity) (ε' / 2 / 2) hε4
  set J := max J0 1 with hJdef
  have hJ1 : 1 ≤ J := le_max_right _ _
  obtain ⟨hOx, hOy⟩ := interleave_ev P X Y (fun N μ Z => μ {ω | ENNReal.ofReal (ε / 12) ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Z ω r)} ≤ ε' / 2 / 2) (hJ0 J (le_max_left _ _))
  -- grid points
  have hG : ∀ i : Fin (J + 1), Tendsto (fun N => P N {ω | ε / 12 ≤
      Fz (k + 1) (X N ω (pt t (gq J i))) - Fz (k + 1) (Y N ω (pt t (gq J i)))}) atTop (𝓝 0) := by
    intro i
    set g : ℝ≥0 := pt t (gq J i) with hg
    have hgm : Measurable fun x : ℝ≥0 → ℕ → ℝ => Fz (k + 1) (x g) :=
      (measurable_Fz _).comp (measurable_pi_apply g)
    have hu : ∀ᶠ N in atTop, AEMeasurable (fun ω => Fz (k + 1) (X N ω g)) (P N) :=
      hXm.mono fun N h => by
        have := hgm.comp_aemeasurable h
        exact this
    have hv : ∀ᶠ N in atTop, AEMeasurable (fun ω => Fz (k + 1) (Y N ω g)) (P N) :=
      hYm.mono fun N h => by
        have := hgm.comp_aemeasurable h
        exact this
    refine close_of_clamp P (fun N ω => Fz (k + 1) (X N ω g)) (fun N ω => Fz (k + 1) (Y N ω g)) hP
      hu hv ?_ ?_ ?_ (ε / 12) (by positivity)
    · intro R hR
      obtain ⟨L, hL⟩ := clamp_conv β k ν _ _ hlim g R hR
      obtain ⟨h1, h2⟩ := interleave_tendsto P X Y
        (fun N μ Z => ∫ ω, clampR R (Fz (k + 1) (Z ω g)) ∂μ) L hL
      simpa using h1.sub h2
    · intro δ hδ
      obtain ⟨R, hR0, hR⟩ := fz_tight β k ν _ _ hlim g δ hδ
      exact ⟨R, hR0, (interleave_ev P X Y
        (fun N μ Z => μ {ω | R ≤ |Fz (k + 1) (Z ω g)|} ≤ ENNReal.ofReal δ) hR).2⟩
    · intro θ hθ
      set θ' := θ / (2 * (((k + 1 : ℕ) : ℝ) + 1)) with hθ'
      have hθ'0 : 0 < θ' := by positivity
      obtain ⟨hTx, hTy⟩ := hTS θ' hθ'0
      have hsum4 : Tendsto (fun N => P N (Bad N) + P N (NO N) +
          P N {ω | ENNReal.ofReal θ' ≤ TS (k + 1) t (fun r : ℝ≥0 => X N ω r)} +
          P N {ω | ENNReal.ofReal θ' ≤ TS (k + 1) t (fun r : ℝ≥0 => Y N ω r)}) atTop (𝓝 0) := by
        simpa using ((hBad.add hNO).add hTx).add hTy
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum4 (fun _ => bot_le)
        fun N => ?_
      refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
      intro ω hω
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨⟨⟨hb, hno⟩, htx⟩, hty⟩ := hcon
      simp only [hBaddef, mem_setOf_eq, not_not] at hb
      obtain ⟨hcx, hcy, hsm⟩ := hb
      simp only [hNOdef, mem_setOf_eq, not_exists, not_and, not_lt] at hno
      simp only [mem_setOf_eq, not_le] at htx hty hω
      have hgmem := pt_mem ht (gq J i)
      have hb2 := (state_bound (k + 1) (X N ω g) (Y N ω g) (hsm g).1 (hsm g).2
        (hno g hgmem)).2
      have hta : tailR (k + 1) (X N ω g) < θ' := by
        have h1 : tailE (k + 1) (X N ω g) ≤ TS (k + 1) t (fun r : ℝ≥0 => X N ω r) :=
          le_iSup (fun q : ℚ => tailE (k + 1) ((fun r : ℝ≥0 => X N ω r) (pt t q))) (gq J i)
        have := h1.trans_lt htx
        rwa [tailE_eq _ _ (hsm g).1, ENNReal.ofReal_lt_ofReal_iff hθ'0] at this
      have htb : tailR (k + 1) (Y N ω g) < θ' := by
        have h1 : tailE (k + 1) (Y N ω g) ≤ TS (k + 1) t (fun r : ℝ≥0 => Y N ω r) :=
          le_iSup (fun q : ℚ => tailE (k + 1) ((fun r : ℝ≥0 => Y N ω r) (pt t q))) (gq J i)
        have := h1.trans_lt hty
        rwa [tailE_eq _ _ (hsm g).2, ENNReal.ofReal_lt_ofReal_iff hθ'0] at this
      have hlt : (((k + 1 : ℕ) : ℝ) + 1) * (tailR (k + 1) (X N ω g) + tailR (k + 1) (Y N ω g))
          < θ := by
        calc _ < (((k + 1 : ℕ) : ℝ) + 1) * (θ' + θ') := by
              apply mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = θ := by rw [hθ']; field_simp; ring
      linarith
  -- assembly
  obtain ⟨hTx, hTy⟩ := hTS (ε / (4 * (4 * ((k + 1 : ℕ) : ℝ) + 2))) (by positivity)
  set A : ℕ → ℝ≥0∞ := fun N => P N (Bad N) + P N (NO N) + (∑ i : Fin (J + 1), P N {ω | ε / 12 ≤
      Fz (k + 1) (X N ω (pt t (gq J i))) - Fz (k + 1) (Y N ω (pt t (gq J i)))}) +
      P N {ω | ENNReal.ofReal (ε / (4 * (4 * ((k + 1 : ℕ) : ℝ) + 2))) ≤
        TS (k + 1) t (fun r : ℝ≥0 => X N ω r)} +
      P N {ω | ENNReal.ofReal (ε / (4 * (4 * ((k + 1 : ℕ) : ℝ) + 2))) ≤
        TS (k + 1) t (fun r : ℝ≥0 => Y N ω r)} with hAdef
  have hA : Tendsto A atTop (𝓝 0) := by
    have := (((hBad.add hNO).add (tendsto_finset_sum (Finset.univ : Finset (Fin (J + 1)))
      fun i _ => hG i)).add hTx).add hTy
    simp only [add_zero, Finset.sum_const_zero] at this
    exact this
  filter_upwards [hA.eventually (eventually_le_nhds (ENNReal.half_pos hε'.ne')), hOx, hOy]
    with N hAN hOxN hOyN
  set S1 : Set (Ω N) := ((Bad N ∪ NO N) ∪ (⋃ i : Fin (J + 1), {ω | ε / 12 ≤
      Fz (k + 1) (X N ω (pt t (gq J i))) - Fz (k + 1) (Y N ω (pt t (gq J i)))})) ∪
      {ω | ENNReal.ofReal (ε / (4 * (4 * ((k + 1 : ℕ) : ℝ) + 2))) ≤
        TS (k + 1) t (fun r : ℝ≥0 => X N ω r)} ∪
      {ω | ENNReal.ofReal (ε / (4 * (4 * ((k + 1 : ℕ) : ℝ) + 2))) ≤
        TS (k + 1) t (fun r : ℝ≥0 => Y N ω r)} with hS1
  have hS1A : P N S1 ≤ A N := by
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
        (measure_iUnion_fintype_le _ _))) le_rfl)) le_rfl)
  set Ox : Set (Ω N) := {ω | ENNReal.ofReal (ε / 12) ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => X N ω r)} with hOxdef
  set Oy : Set (Ω N) := {ω | ENNReal.ofReal (ε / 12) ≤
      Osc (k + 1) t (t / J) (fun r : ℝ≥0 => Y N ω r)} with hOydef
  have hsub : {ω | ENNReal.ofReal ε ≤
      PowerOfDUniversality.Fluid.supDistL1 (X N ω) (Y N ω) t} ⊆ S1 ∪ Ox ∪ Oy := by
    intro ω hω
    by_contra hcon
    simp only [hS1, hOxdef, hOydef, mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨⟨⟨⟨⟨hb, hno⟩, hgi⟩, htx⟩, hty⟩, hox⟩, hoy⟩ := hcon
    simp only [hBaddef, mem_setOf_eq, not_not] at hb
    obtain ⟨hcx, hcy, hsm⟩ := hb
    simp only [hNOdef, mem_setOf_eq, not_exists, not_and, not_lt] at hno
    simp only [mem_setOf_eq, not_le] at hgi htx hty hox hoy hω
    have pb := path_bound (k + 1) t ht J hJ1 (X N ω) (Y N ω) (fun s hs => hcx.2.1 s hs)
      (fun s hs => hcy.2.1 s hs) (fun s _ => (hsm s).1) (fun s _ => (hsm s).2)
      (fun s hs m => hno s hs m)
    have hGmax : Gmax (k + 1) t J (fun r : ℝ≥0 => X N ω r) (fun r : ℝ≥0 => Y N ω r) <
        ENNReal.ofReal (ε / 12) := by
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (J + 1) =>
        ENNReal.ofReal (Fz (k + 1) (X N ω (pt t (gq J i))) - Fz (k + 1) (Y N ω (pt t (gq J i)))))
      unfold Gmax
      rw [← hi]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hgi i)
    have := final_arith (k + 1) ε hε _ _ _ _ _ hGmax hox hoy htx hty
    exact absurd (hω.trans pb) (not_le.mpr this)
  calc P N {ω | ENNReal.ofReal ε ≤ PowerOfDUniversality.Fluid.supDistL1 (X N ω) (Y N ω) t}
      ≤ P N (S1 ∪ Ox ∪ Oy) := measure_mono hsub
    _ ≤ A N + P N Ox + P N Oy :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add hS1A le_rfl)) le_rfl)
    _ ≤ ε' / 2 + ε' / 2 / 2 + ε' / 2 / 2 := add_le_add (add_le_add hAN hOxN) hOyN
    _ = ε' := by rw [add_assoc, ENNReal.add_halves, ENNReal.add_halves]

end PowerOfDUniversality.Diffusion.K2D

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X Y : ∀ N, Ω N → ℝ → ℕ → ℝ)
    (hlim : HasDiffusionLimit24 (Ω := fun j => Ω (j / 2)) β k ν (fun j => P (j / 2))
      (fun j ω => if j % 2 = 0 then X (j / 2) ω else Y (j / 2) ω))
    (hP : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    (hXm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => X N ω t) (P N))
    (hYm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => Y N ω t) (P N))
    (hXc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (X N ω))
    (hYc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (Y N ω))
    (hsum : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), ∀ s : ℝ, Summable (X N ω s) ∧ Summable (Y N ω s))
    (hord : ∀ t : ℝ, 0 ≤ t → Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, ∃ m : ℕ,
      ∑' i, (if m ≤ i then X N ω s i - Y N ω s i else 0) < 0}) atTop (𝓝 0)) :
    CloseInProb P X Y :=
  PowerOfDUniversality.Diffusion.K2D.close_of_ordered_common_limit β k ν P X Y hlim hP hXm hYm hXc hYc
    hsum hord
