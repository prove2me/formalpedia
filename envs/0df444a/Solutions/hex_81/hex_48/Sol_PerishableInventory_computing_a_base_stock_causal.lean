-- Prove2me | solution 1 for PerishableInventory.computing_a_base_stock_causal
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T07:25:05.98965+00:00
-- url     : https://prove2.me/submissions/b7fd4dd8-61cb-445b-82fa-05fa41f4c2cc

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing
import Theorems.hex_86.hex_36.Thm_PerishableInventory_expiry_rate_shape
import Theorems.hex_b8.hex_9b.Thm_PerishableInventory_one_level_guarantee

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace CalAux

lemma packing_set_finite (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Finite := by
  apply Set.Finite.subset (((Finset.range n).powerset.finite_toSet).image
    (fun J => ∑ i ∈ J, windowSurplus m d y i))
  rintro x ⟨J, hJ, rfl⟩
  refine ⟨J, Finset.mem_coe.2 (Finset.mem_powerset.2 ?_), rfl⟩
  intro i hi
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have := hJ'.1 i hi
  rw [Finset.mem_range]
  omega

lemma empty_mem (m n : ℕ) : (∅ : Finset ℕ) ∈ windowCollections m n := by
  show (∀ i ∈ (∅ : Finset ℕ), i + m ≤ n) ∧
    ∀ i ∈ (∅ : Finset ℕ), ∀ j ∈ (∅ : Finset ℕ), i < j → i + m ≤ j
  simp

lemma le_packing {m n : ℕ} (hm : 1 ≤ m) (d y : ℕ → ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J, windowSurplus m d y i ≤ packing m n d y :=
  le_csSup (packing_set_finite m n hm d y).bddAbove ⟨J, hJ, rfl⟩

lemma packing_attained (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∃ J ∈ windowCollections m n, packing m n d y = ∑ i ∈ J, windowSurplus m d y i := by
  have hne : {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Nonempty :=
    ⟨0, ∅, empty_mem m n, by simp⟩
  exact hne.csSup_mem (packing_set_finite m n hm d y)

lemma pack_nonneg {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    0 ≤ packing m n d (fun _ => s) := by
  have := le_packing hm d (fun _ => s) (empty_mem m n)
  simpa using this

lemma pack_upper {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    packing m n d (fun _ => s) ≤
      ∑ i ∈ Finset.range n, max 0 (windowSurplus m d (fun _ => s) i) := by
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun _ => s)
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have hsub : J ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.2 (by have := hJ'.1 i hi; omega)
  rw [e]
  calc ∑ i ∈ J, windowSurplus m d (fun _ => s) i
      ≤ ∑ i ∈ J, max 0 (windowSurplus m d (fun _ => s) i) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _

lemma pack_meas {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} {M : MeasurableSpace Ω} (D : ℕ → Ω → ℝ)
    (hD : ∀ k, Measurable[M] (D k)) (s : ℝ) :
    ∀ n, Measurable[M] (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).2.1 _ n hn
      rw [e]
      exact (ih (n - 1) (by omega)).max ((ih (n - m) (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ fun j _ => hD _)))

lemma pack_integrable {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k))
    (hDint : ∀ k, Integrable (D k) P) (s : ℝ) (n : ℕ) :
    Integrable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) P := by
  refine Integrable.mono'
    (g := fun ω => ∑ i ∈ Finset.range n, (|s| + ∑ j ∈ Finset.range m, |D (i + j) ω|)) ?_
    (pack_meas hm D hD s n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  · exact integrable_finsetSum _ fun i _ =>
      (integrable_const _).add (integrable_finsetSum _ fun j _ => (hDint _).abs)
  · rw [Real.norm_eq_abs, abs_of_nonneg (pack_nonneg hm _ s n)]
    refine (pack_upper hm _ s n).trans (Finset.sum_le_sum fun i _ => ?_)
    apply max_le (by positivity)
    simp only [windowSurplus]
    have h1 := Finset.abs_sum_le_sum_abs (fun j => D (i + j) ω) (Finset.range m)
    linarith [le_abs_self s, neg_le_abs (∑ j ∈ Finset.range m, D (i + j) ω)]

/-- Packing on n periods only looks at the first n demands. -/
lemma surplus_congr {m n : ℕ} {d d' : ℕ → ℝ} (y : ℕ → ℝ) (h : ∀ k < n, d k = d' k)
    {i : ℕ} (hi : i + m ≤ n) : windowSurplus m d y i = windowSurplus m d' y i := by
  simp only [windowSurplus]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h _ (by rw [Finset.mem_range] at hj; omega)

lemma packing_congr (m n : ℕ) {d d' : ℕ → ℝ} (y : ℕ → ℝ) (h : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have key : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    exact Finset.sum_congr rfl fun i hi => surplus_congr y h (hJ'.1 i hi)
  unfold packing
  congr 1
  ext x
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, key J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (key J hJ).symm⟩

/-- The demand path of a block of L periods read backward. -/
def rev (L : ℕ) (d : ℕ → ℝ) : ℕ → ℝ := fun k => d (L - 1 - k)

lemma reflect_mem {m n : ℕ} {J : Finset ℕ} (hJ : J ∈ windowCollections m n) :
    J.image (fun i => n - m - i) ∈ windowCollections m n := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  show (∀ i ∈ J.image (fun i => n - m - i), i + m ≤ n) ∧
    ∀ i ∈ J.image (fun i => n - m - i), ∀ j ∈ J.image (fun i => n - m - i), i < j → i + m ≤ j
  constructor
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    have := hJ'.1 a ha
    omega
  · intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    have h1 := hJ'.1 a ha
    have h2 := hJ'.1 b hb
    have hba : b < a := by omega
    have := hJ'.2 b hb a ha hba
    omega

lemma reflect_sum {m n : ℕ} (d : ℕ → ℝ) (s : ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m d (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m (rev n d) (fun _ => s) i := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hJ'.1 i hi
    simp only [windowSurplus]
    congr 1
    rw [← Finset.sum_range_reflect (fun j => rev n d (i + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (n - m - i + j) = d (n - 1 - (i + (m - 1 - j)))
    congr 1
    omega
  · intro a ha b hb hab
    have h1 := hJ'.1 a ha
    have h2 := hJ'.1 b hb
    simp only at hab
    omega

/-- Packing a block forward or backward gives the same value. -/
lemma packing_reverse (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    packing m n (rev n d) (fun _ => s) = packing m n d (fun _ => s) := by
  apply le_antisymm
  · obtain ⟨J, hJ, e⟩ := packing_attained m n hm (rev n d) (fun _ => s)
    rw [e, ← reflect_sum d s hJ]
    exact le_packing hm d _ (reflect_mem hJ)
  · obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun _ => s)
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    have h1 := reflect_sum (rev n d) s hJ
    have h2 : ∑ i ∈ J, windowSurplus m (rev n (rev n d)) (fun _ => s) i =
        ∑ i ∈ J, windowSurplus m d (fun _ => s) i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      refine surplus_congr _ (fun k hk => ?_) (hJ'.1 i hi)
      show d (n - 1 - (n - 1 - k)) = d k
      congr 1
      omega
    rw [e, ← h2, ← h1]
    exact le_packing hm _ _ (reflect_mem hJ)

/-- R_t: the gain from admitting a window that starts at t, computed backward from the end
of a block of L periods. -/
noncomputable def gain (m L : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) : ℝ :=
  packing m (L - t) (rev L d) (fun _ => s) - packing m (L - (t + 1)) (rev L d) (fun _ => s)

lemma gain_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) :
    0 ≤ gain m L d s t := by
  unfold gain
  rcases Nat.lt_or_ge (L - t) m with h | h
  · rw [(packing_recursion m hm (rev L d)).1 _ (L - t) h,
      (packing_recursion m hm (rev L d)).1 _ (L - (t + 1)) (by omega)]
    simp
  · have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) h
    have e2 : L - t - 1 = L - (t + 1) := by omega
    rw [e2] at e
    rw [e]
    linarith [le_max_left (packing m (L - (t + 1)) (rev L d) (fun _ => s))
      (packing m (L - t - m) (rev L d) (fun _ => s) +
        windowSurplus m (rev L d) (fun _ => s) (L - t - m))]

/-- A positive gain at t comes from a complete window starting at t, and the gains over
that window add up to its surplus. -/
lemma gain_window (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ)
    (hpos : 0 < gain m L d s t) :
    t + m ≤ L ∧ ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      s - ∑ j ∈ Finset.range m, d (t + j) := by
  have hlt : m ≤ L - t := by
    by_contra hcon
    rw [not_le] at hcon
    have h0 : gain m L d s t = 0 := by
      unfold gain
      rw [(packing_recursion m hm (rev L d)).1 _ (L - t) hcon,
        (packing_recursion m hm (rev L d)).1 _ (L - (t + 1)) (by omega), sub_zero]
    linarith
  refine ⟨by omega, ?_⟩
  have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) hlt
  have e2 : L - t - 1 = L - (t + 1) := by omega
  rw [e2] at e
  have hgt : packing m (L - (t + 1)) (rev L d) (fun _ => s) <
      packing m (L - t) (rev L d) (fun _ => s) := by
    have h0 : 0 < packing m (L - t) (rev L d) (fun _ => s) -
        packing m (L - (t + 1)) (rev L d) (fun _ => s) := hpos
    linarith
  have e3 : packing m (L - t) (rev L d) (fun _ => s) =
      packing m (L - t - m) (rev L d) (fun _ => s) +
        windowSurplus m (rev L d) (fun _ => s) (L - t - m) := by
    rw [e] at hgt ⊢
    rcases le_total (packing m (L - (t + 1)) (rev L d) (fun _ => s))
        (packing m (L - t - m) (rev L d) (fun _ => s) +
          windowSurplus m (rev L d) (fun _ => s) (L - t - m)) with h | h
    · exact max_eq_right h
    · exfalso
      rw [max_eq_left h] at hgt
      exact lt_irrefl _ hgt
  have htel : ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      packing m (L - t) (rev L d) (fun _ => s) - packing m (L - (t + m)) (rev L d) (fun _ => s) := by
    have h1 := Finset.sum_range_sub' (fun j => packing m (L - (t + j)) (rev L d) (fun _ => s)) m
    simp only [add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gain, Nat.add_assoc]
  have e5 : ∑ j ∈ Finset.range m, rev L d (L - t - m + j) = ∑ j ∈ Finset.range m, d (t + j) := by
    rw [← Finset.sum_range_reflect (fun j => d (t + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (L - 1 - (L - t - m + j)) = d (t + (m - 1 - j))
    congr 1
    omega
  rw [htel, e3]
  have e4 : L - (t + m) = L - t - m := by omega
  rw [e4]
  simp only [windowSurplus]
  rw [e5]
  ring

/-- The gains of a block add up to its packing value. -/
lemma gain_sum (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    ∑ t ∈ Finset.range L, gain m L d s t = packing m L d (fun _ => s) := by
  have h1 := Finset.sum_range_sub' (fun t => packing m (L - t) (rev L d) (fun _ => s)) L
  simp only [Nat.sub_zero, Nat.sub_self] at h1
  unfold gain
  rw [h1, (packing_recursion m hm (rev L d)).1 (fun _ => s) 0 (by omega), sub_zero,
    packing_reverse m L hm d s]

/-- The gain at t only depends on demand from t on. -/
lemma gain_future (m L : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) :
    gain m L d s t = packing m (L - t) (fun k => d (t + (L - 1 - t - k))) (fun _ => s) -
      packing m (L - (t + 1)) (fun k => d (t + (L - 1 - t - k))) (fun _ => s) := by
  unfold gain
  congr 1
  · exact packing_congr m _ _ fun k hk => by
      show d (L - 1 - k) = d (t + (L - 1 - t - k))
      congr 1
      omega
  · exact packing_congr m _ _ fun k hk => by
      show d (L - 1 - k) = d (t + (L - 1 - t - k))
      congr 1
      omega

noncomputable def ind (s y : ℝ) : ℝ := if s ≤ y then 1 else 0

lemma measurable_ind (s : ℝ) : Measurable (ind s) := by
  show Measurable (fun y : ℝ => if s ≤ y then (1 : ℝ) else 0)
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Greedy covering: on dates with stock at least s, positive gains are paid for by expiry. -/
lemma greedy (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (Y E : ℕ → ℝ)
    (hE : ∀ t, 0 ≤ E t)
    (hwin : ∀ t, t + m ≤ L →
      Y t - ∑ j ∈ Finset.range m, d (t + j) ≤ ∑ j ∈ Finset.range m, E (t + j)) :
    ∀ a, ∑ t ∈ Finset.Ico a L, ind s (Y t) * gain m L d s t ≤ ∑ t ∈ Finset.Ico a L, E t := by
  suffices H : ∀ k a, L - a ≤ k →
      ∑ t ∈ Finset.Ico a L, ind s (Y t) * gain m L d s t ≤ ∑ t ∈ Finset.Ico a L, E t from
    fun a => H _ a le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    rcases le_or_gt L a with haL | haL
    · rw [Finset.Ico_eq_empty_of_le haL]
      simp
    · by_cases hc : s ≤ Y a ∧ 0 < gain m L d s a
      · obtain ⟨htm, hsum⟩ := gain_window m L hm d s a hc.2
        have h1 : a ≤ a + m := by omega
        rw [← Finset.sum_Ico_consecutive _ h1 htm, ← Finset.sum_Ico_consecutive _ h1 htm]
        have hA : ∑ t ∈ Finset.Ico a (a + m), ind s (Y t) * gain m L d s t ≤
            ∑ t ∈ Finset.Ico a (a + m), gain m L d s t :=
          Finset.sum_le_sum fun t _ => by
            have := gain_nonneg m L hm d s t
            unfold ind
            split_ifs
            · rw [one_mul]
            · rw [zero_mul]; exact this
        have hB : ∑ t ∈ Finset.Ico a (a + m), gain m L d s t =
            s - ∑ j ∈ Finset.range m, d (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact hsum
        have hC : ∑ t ∈ Finset.Ico a (a + m), E t = ∑ j ∈ Finset.range m, E (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        have hW := hwin a htm
        have hrest := ih (L - (a + m)) (by omega) (a + m) le_rfl
        rw [hC]
        linarith [hc.1]
      · have hskip : ind s (Y a) * gain m L d s a ≤ E a := by
          unfold ind
          split_ifs with hYa
          · have h0 : gain m L d s a = 0 := by
              rcases (gain_nonneg m L hm d s a).lt_or_eq with h | h
              · exact absurd ⟨hYa, h⟩ hc
              · exact h.symm
            rw [h0, mul_zero]; exact hE a
          · rw [zero_mul]; exact hE a
        rw [Finset.sum_eq_sum_Ico_succ_bot haL, Finset.sum_eq_sum_Ico_succ_bot haL]
        have hrest := ih (L - (a + 1)) (by omega) (a + 1) le_rfl
        linarith

lemma postOrder_nonneg {m : ℕ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (r : ℝ) (k : ℕ) :
    0 ≤ postOrder m x r k := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact add_nonneg (hx k) (le_max_left _ _)
  · simp only [postOrder, if_neg hk]
    exact hx k

lemma leftover_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (dd : ℝ) (k : ℕ) :
    0 ≤ leftover v dd k :=
  le_min (hv k) (le_max_left _ _)

lemma postOrder_of_ne {m : ℕ} (x : ℕ → ℝ) (r : ℝ) {k : ℕ} (hk : k ≠ m - 1) :
    postOrder m x r k = x k := by
  simp only [postOrder, if_neg hk]

lemma ageStock_of_lt {m : ℕ} (v : ℕ → ℝ) (dd : ℝ) {k : ℕ} (hk : k + 1 < m) :
    ageStock m v dd k = leftover v dd (k + 1) := by
  simp only [ageStock, if_pos hk]

/-- Units left in the oldest buckets after FIFO service. -/
lemma sum_leftover {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) {dd : ℝ} (hd : 0 ≤ dd) (K : ℕ) :
    ∑ k ∈ Finset.range K, leftover v dd k = max 0 (∑ k ∈ Finset.range K, v k - dd) := by
  induction K with
  | zero => simp [hd]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [leftover, Finset.sum_range_succ]
    have hvK := hv K
    rcases le_or_gt dd (∑ k ∈ Finset.range K, v k) with h1 | h1
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k - dd),
        max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k + v K - dd),
        min_eq_left (by linarith : v K ≤ ∑ k ∈ Finset.range K, v k + v K - dd)]
      ring
    · rcases le_or_gt dd (∑ k ∈ Finset.range K, v k + v K) with h2 | h2
      · rw [max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k - dd ≤ 0),
          max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k + v K - dd),
          min_eq_right (by linarith : ∑ k ∈ Finset.range K, v k + v K - dd ≤ v K)]
        ring
      · rw [max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k - dd ≤ 0),
          max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k + v K - dd ≤ 0),
          min_eq_right hvK]
        ring

/-- The units on hand after ordering in a period that do not sell during their lifetime
window expire inside it. -/
lemma window_core (m : ℕ) (x : ℕ → ℕ → ℝ) (y d : ℕ → ℝ)
    (hx : ∀ i k, 0 ≤ x i k) (hd : ∀ i, 0 ≤ d i)
    (hdyn : ∀ i, x (i + 1) = ageStock m (postOrder m (x i) (y i)) (d i)) :
    ∑ k ∈ Finset.range m, postOrder m (x 0) (y 0) k - ∑ i ∈ Finset.range m, d i ≤
      ∑ i ∈ Finset.range m, leftover (postOrder m (x i) (y i)) (d i) 0 := by
  have hstep : ∀ i, i < m →
      ∑ k ∈ Finset.range (m - i), postOrder m (x i) (y i) k - d i ≤
        leftover (postOrder m (x i) (y i)) (d i) 0 +
          ∑ k ∈ Finset.range (m - (i + 1)), postOrder m (x (i + 1)) (y (i + 1)) k := by
    intro i hi
    obtain ⟨n, hn⟩ : ∃ n, m - i = n + 1 := ⟨m - i - 1, by omega⟩
    have hn' : m - (i + 1) = n := by omega
    rw [hn, hn', hdyn i]
    have e : ∑ k ∈ Finset.range n,
        postOrder m (ageStock m (postOrder m (x i) (y i)) (d i)) (y (i + 1)) k =
          ∑ k ∈ Finset.range n, leftover (postOrder m (x i) (y i)) (d i) (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [postOrder_of_ne _ _ (show k ≠ m - 1 by omega),
        ageStock_of_lt _ _ (show k + 1 < m by omega)]
    rw [e]
    have hsum := sum_leftover (postOrder_nonneg (m := m) (hx i) (y i)) (hd i) (n + 1)
    rw [Finset.sum_range_succ'] at hsum
    have hmax := le_max_right 0 (∑ k ∈ Finset.range (n + 1), postOrder m (x i) (y i) k - d i)
    linarith
  have hind : ∀ n, n ≤ m →
      ∑ k ∈ Finset.range m, postOrder m (x 0) (y 0) k - ∑ i ∈ Finset.range n, d i ≤
        ∑ i ∈ Finset.range n, leftover (postOrder m (x i) (y i)) (d i) 0 +
          ∑ k ∈ Finset.range (m - n), postOrder m (x n) (y n) k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h := hind m le_rfl
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero] at h
  exact h

lemma meas_postOrder {Ω : Type*} {M : MeasurableSpace Ω} (m : ℕ) {X : Ω → ℕ → ℝ} {r : Ω → ℝ}
    (hX : ∀ j, Measurable[M] (fun ω => X ω j)) (hr : Measurable[M] r) (k : ℕ) :
    Measurable[M] (fun ω => postOrder m (X ω) (r ω) k) := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact (hX k).add (measurable_const.max
      (hr.sub (Finset.measurable_sum (Finset.range m) (fun j _ => hX j))))
  · simp only [postOrder, if_neg hk]
    exact hX k

lemma meas_leftover {Ω : Type*} {M : MeasurableSpace Ω} {V : Ω → ℕ → ℝ} {D : Ω → ℝ}
    (hV : ∀ j, Measurable[M] (fun ω => V ω j)) (hD : Measurable[M] D) (k : ℕ) :
    Measurable[M] (fun ω => leftover (V ω) (D ω) k) := by
  simp only [leftover]
  exact (hV k).min (measurable_const.max
    ((Finset.measurable_sum (Finset.range (k + 1)) (fun j _ => hV j)).sub hD))

lemma preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      exact leftover_nonneg (postOrder_nonneg ih _) _ _
    · simp only [preInv, ageStock, if_neg hk]
      exact le_refl 0

lemma stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg fun k _ => postOrder_nonneg (preInv_nonneg m d y t) _ k

lemma expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t :=
  leftover_nonneg (postOrder_nonneg (preInv_nonneg m d y t) _) _ _

lemma meas_preInv {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) :
    ∀ t k, Measurable[S.𝓕 t]
      (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t k) := by
  intro t
  induction t with
  | zero =>
    intro k
    simp only [preInv]
    exact measurable_const
  | succ t ih =>
    intro k
    have hle : S.𝓕 t ≤ S.𝓕 (t + 1) := S.𝓕.mono (Nat.le_succ t)
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      have hX : ∀ i, Measurable[S.𝓕 (t + 1)]
          (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t i) :=
        fun i => (ih i).mono hle le_rfl
      have hy : Measurable[S.𝓕 (t + 1)] (fun ω => π.y t ω) := (π.adapted t).mono hle le_rfl
      have hV : ∀ j, Measurable[S.𝓕 (t + 1)] (fun ω =>
          postOrder m (preInv m (fun j => S.D j ω) (fun j => π.y j ω) t) (π.y t ω) j) :=
        fun j => meas_postOrder m hX hy j
      exact meas_leftover hV (S.meas t) (k + 1)
    · simp only [preInv, ageStock, if_neg hk]
      exact measurable_const

lemma meas_stock {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m t : ℕ) :
    Measurable[S.𝓕 t]
      (fun ω => stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t) := by
  simp only [stockAfterOrder, postInv]
  exact Finset.measurable_sum (Finset.range m)
    (fun k _ => meas_postOrder m (meas_preInv S π m t) (π.adapted t) k)

lemma demand_meas {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) : Measurable (S.D k) :=
  (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl

lemma demand_iIndep {μ : Measure ℝ} (S : DemandEnv μ) : iIndepFun S.D S.P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hns : n ∉ s := fun hn => lt_irrefl n (hlt n hn)
    rw [Finset.set_biInter_insert, Finset.prod_insert hns]
    have hB : MeasurableSet[S.𝓕 n] (⋂ i ∈ s, S.D i ⁻¹' sets i) := by
      refine Finset.measurableSet_biInter s fun i hi => ?_
      have hi' := hlt i hi
      exact ((S.meas i).mono (S.𝓕.mono (show i + 1 ≤ n by omega)) le_rfl)
        (hsets i (Finset.mem_insert_of_mem hi))
    have hA : MeasurableSet[MeasurableSpace.comap (S.D n) inferInstance] (S.D n ⁻¹' sets n) :=
      MeasurableSpace.measurableSet_comap.2 ⟨sets n, hsets n (Finset.mem_insert_self n s), rfl⟩
    rw [(Indep_iff _ _ _).1 (S.indep n) _ _ hA hB,
      ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]

lemma demand_law_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k : ℕ) :
    S.P.map (fun ω (t : ℕ) => S.D (t + k) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  have hind : iIndepFun (fun t => S.D (t + k)) S.P :=
    (demand_iIndep S).precomp (g := fun t => t + k) (fun a b hab => by simpa using hab)
  refine (hind.map_fun_eq_infinitePi_map (fun t => demand_meas S (t + k))).trans ?_
  congr 1
  funext t
  exact S.law (t + k)

lemma demand_ae_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have e : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω
    simp
  rw [e, ← Measure.map_apply (demand_meas S t) measurableSet_Iio, S.law t, hμ]

/-- Demand from period i on, prefixed by a variable known at period i. -/
noncomputable def augSeq {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ) :
    ℕ → S.Ω → ℝ
  | 0 => Y
  | k + 1 => S.D (i + k)

lemma augSeq_iIndep {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 i] Y) : iIndepFun (augSeq S i Y) S.P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hns : n ∉ s := fun hn => lt_irrefl n (hlt n hn)
    rw [Finset.set_biInter_insert, Finset.prod_insert hns]
    cases n with
    | zero =>
      have hs : s = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx => absurd (hlt x hx) (Nat.not_lt_zero x)
      subst hs
      simp
    | succ k =>
      have hB : MeasurableSet[S.𝓕 (i + k)] (⋂ j ∈ s, augSeq S i Y j ⁻¹' sets j) := by
        refine Finset.measurableSet_biInter s fun j hj => ?_
        have hj' := hlt j hj
        have hmj : Measurable[S.𝓕 (i + k)] (augSeq S i Y j) := by
          cases j with
          | zero => exact hY.mono (S.𝓕.mono (by omega)) le_rfl
          | succ l => exact (S.meas (i + l)).mono (S.𝓕.mono (by omega)) le_rfl
        exact hmj (hsets j (Finset.mem_insert_of_mem hj))
      have hA : MeasurableSet[MeasurableSpace.comap (S.D (i + k)) inferInstance]
          (augSeq S i Y (k + 1) ⁻¹' sets (k + 1)) :=
        MeasurableSpace.measurableSet_comap.2
          ⟨sets (k + 1), hsets (k + 1) (Finset.mem_insert_self _ s), rfl⟩
      rw [(Indep_iff _ _ _).1 (S.indep (i + k)) _ _ hA hB,
        ih (fun j hj => hsets j (Finset.mem_insert_of_mem hj))]

noncomputable def lossAt (h p s x : ℝ) : ℝ := h * max 0 (s - x) + p * max 0 (x - s)

lemma lossAt_nonneg {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s x : ℝ) : 0 ≤ lossAt h p s x :=
  add_nonneg (mul_nonneg hh (le_max_left _ _)) (mul_nonneg hp (le_max_left _ _))

lemma lossAt_meas2 (h p : ℝ) : Measurable (fun q : ℝ × ℝ => lossAt h p q.1 q.2) := by
  unfold lossAt
  fun_prop

lemma loss_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a : ℝ) :
    Integrable (fun x => h * max 0 (a - x) + p * max 0 (x - a)) μ := by
  have hm : Measurable (fun x : ℝ => h * max 0 (a - x) + p * max 0 (x - a)) := by
    fun_prop
  have hg : Integrable (fun x : ℝ => (h + p) * (|a| + |x|)) μ :=
    ((integrable_const |a|).add hint.abs).const_mul (h + p)
  refine Integrable.mono' hg hm.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  have h1 : max 0 (a - x) ≤ |a| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self a, neg_le_abs x])
  have h2 : max 0 (x - a) ≤ |a| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self x, neg_le_abs a])
  have hnn : 0 ≤ h * max 0 (a - x) + p * max 0 (x - a) := lossAt_nonneg hh hp a x
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_le_mul_of_nonneg_left h2 hp]

lemma sub_ge_Iic {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z x : ℝ) :
    (a - z) * ((h + p) * (Set.Iic z).indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z)) := by
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  by_cases hx : x ≤ z
  · rw [if_pos hx, max_eq_right (by linarith : (0:ℝ) ≤ z - x),
      max_eq_left (by linarith : x - z ≤ 0)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
  · rw [if_neg hx]
    push_neg at hx
    rw [max_eq_left (by linarith : z - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - z)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith

lemma sub_ge_Iio {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z x : ℝ) :
    (a - z) * ((h + p) * (Set.Iio z).indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z)) := by
  simp only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply]
  by_cases hx : x < z
  · rw [if_pos hx, max_eq_right (by linarith : (0:ℝ) ≤ z - x),
      max_eq_left (by linarith : x - z ≤ 0)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
  · rw [if_neg hx]
    push_neg at hx
    rw [max_eq_left (by linarith : z - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - z)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith

lemma mismatch_sub_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hpt : ∀ x, (a - z) * ((h + p) * s.indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z))) :
    (a - z) * ((h + p) * μ.real s - p) ≤ mismatch μ h p a - mismatch μ h p z := by
  have hia := loss_integrable μ hint hh hp a
  have hiz := loss_integrable μ hint hh hp z
  have hI : Integrable (s.indicator (1 : ℝ → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  have hL : Integrable (fun x => (a - z) * ((h + p) * s.indicator 1 x - p)) μ :=
    ((hI.const_mul (h + p)).sub (integrable_const p)).const_mul (a - z)
  have h2 : ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ =
      (a - z) * ((h + p) * μ.real s - p) := by
    rw [integral_const_mul, integral_sub (hI.const_mul (h + p)) (integrable_const p),
      integral_const_mul, integral_indicator_one hs, integral_const]
    simp
  have h1' : ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ ≤
      ∫ x, ((h * max 0 (a - x) + p * max 0 (x - a)) -
        (h * max 0 (z - x) + p * max 0 (x - z))) ∂μ :=
    integral_mono hL (hia.sub hiz) hpt
  calc (a - z) * ((h + p) * μ.real s - p)
      = ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ := h2.symm
    _ ≤ ∫ x, ((h * max 0 (a - x) + p * max 0 (x - a)) -
        (h * max 0 (z - x) + p * max 0 (x - z))) ∂μ := h1'
    _ = mismatch μ h p a - mismatch μ h p z := integral_sub hia hiz

lemma nvTarget_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    0 ≤ nvTarget μ h p ∧ p / (p + h) ≤ μ.real (Set.Iic (nvTarget μ h p)) ∧
      μ.real (Set.Iio (nvTarget μ h p)) ≤ p / (p + h) := by
  set q := p / (p + h) with hq
  have hq0 : 0 < q := div_pos hp (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set A : Set ℝ := {y : ℝ | 0 ≤ y ∧ q ≤ (μ (Set.Iic y)).toReal} with hA
  have hz : nvTarget μ h p = sInf A := rfl
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hAne : A.Nonempty := by
    have h1 : ∀ᶠ y in atTop, q < cdf μ y := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hq1)
    obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  have hAbdd : BddBelow A := ⟨0, fun y hy => hy.1⟩
  have hz0 : 0 ≤ sInf A := le_csInf hAne (fun y hy => hy.1)
  refine ⟨by rw [hz]; exact hz0, ?_, ?_⟩
  · rw [hz, ← cdf_eq_real]
    have hcont : ContinuousWithinAt (cdf μ) (Set.Ioi (sInf A)) (sInf A) :=
      ((cdf μ).right_continuous (sInf A)).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto hcont.tendsto (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨a, haA, hay⟩ := exists_lt_of_csInf_lt hAne (show sInf A < y from hy)
    have h1 : q ≤ cdf μ a := by rw [← hcdf]; exact haA.2
    exact h1.trans ((cdf μ).mono hay.le)
  · rw [hz]
    set z := sInf A
    have hle : ∀ y < z, μ (Set.Iic y) ≤ ENNReal.ofReal q := by
      intro y hy
      by_cases hy0 : y < 0
      · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (fun x hx => lt_of_le_of_lt hx hy0)
          _ = 0 := hμ
          _ ≤ ENNReal.ofReal q := zero_le
      · push_neg at hy0
        have hnot : y ∉ A := fun hyA => absurd (csInf_le hAbdd hyA) (not_le.2 hy)
        have hlt : (μ (Set.Iic y)).toReal < q := by
          by_contra hc
          exact hnot ⟨hy0, not_lt.1 hc⟩
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq0.le).2 hlt.le
    have hU : Set.Iio z = ⋃ n : ℕ, Set.Iic (z - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone (fun n : ℕ => Set.Iic (z - 1 / ((n : ℝ) + 1))) := by
      intro n k hnk
      have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact Set.Iic_subset_Iic.2 (by linarith)
    have hbound : μ (Set.Iio z) ≤ ENNReal.ofReal q := by
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun n => hle _ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hq0.le hbound

lemma nvCost_le_mismatch (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (a : ℝ) :
    nvCost μ h p ≤ mismatch μ h p a := by
  obtain ⟨_, hR, hL⟩ := nvTarget_spec μ hμ hh hp
  set z := nvTarget μ h p
  have hph : 0 < p + h := by linarith
  show mismatch μ h p z ≤ mismatch μ h p a
  rcases le_total z a with hza | haz
  · have h1 := mismatch_sub_ge μ hint hh.le hp.le a z (Set.Iic z) measurableSet_Iic
      (sub_ge_Iic hh.le hp.le a z)
    have h2 : 0 ≤ (h + p) * μ.real (Set.Iic z) - p := by
      have := (div_le_iff₀ hph).1 hR
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hza) h2]
  · have h1 := mismatch_sub_ge μ hint hh.le hp.le a z (Set.Iio z) measurableSet_Iio
      (sub_ge_Iio hh.le hp.le a z)
    have h2 : (h + p) * μ.real (Set.Iio z) - p ≤ 0 := by
      have := (le_div_iff₀ hph).1 hL
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 haz) (neg_nonneg.2 h2)]

lemma nvCost_nonneg (μ : Measure ℝ) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) : 0 ≤ nvCost μ h p := by
  unfold nvCost mismatch
  exact integral_nonneg fun x => lossAt_nonneg hh hp _ x

lemma mismatch_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (y : ℝ) :
    ∫⁻ x, ENNReal.ofReal (lossAt h p y x) ∂μ = ENNReal.ofReal (mismatch μ h p y) :=
  (ofReal_integral_eq_lintegral_ofReal (loss_integrable μ hint hh hp y)
    (ae_of_all _ fun x => lossAt_nonneg hh hp y x)).symm

lemma lintegral_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X) (hind : IndepFun Y X P)
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G (Y ω, X ω) ∂P = ∫⁻ ω, (∫⁻ x, G (Y ω, x) ∂(P.map X)) ∂P := by
  have hlaw : P.map (fun ω => (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← lintegral_map hG (hY.prodMk hX), hlaw, lintegral_prod _ hG.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' (ν := P.map X) hG) hY]

lemma sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞)
    (s : Finset ℕ) :
    ∑ t ∈ s, ∫⁻ ω, f t ω ∂P ≤ ∫⁻ ω, ∑ t ∈ s, f t ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc ∫⁻ ω, f a ω ∂P + ∑ t ∈ s, ∫⁻ ω, f t ω ∂P
        ≤ ∫⁻ ω, f a ω ∂P + ∫⁻ ω, ∑ t ∈ s, f t ω ∂P := by gcongr
      _ ≤ ∫⁻ ω, (f a ω + ∑ t ∈ s, f t ω) ∂P := le_lintegral_add _ _
      _ = ∫⁻ ω, ∑ t ∈ insert a s, f t ω ∂P := by simp [Finset.sum_insert ha]


lemma demand_integrable {μ : Measure ℝ} (hint : Integrable id μ) (S : DemandEnv μ) (k : ℕ) :
    Integrable (S.D k) S.P := by
  have h1 : Integrable id (S.P.map (S.D k)) := by rw [S.law k]; exact hint
  exact h1.comp_measurable (demand_meas S k)

/-- The units on hand after ordering in period t that do not sell during their lifetime window
expire inside it, for any policy started from an empty store. -/
lemma window_env (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (t : ℕ) :
    stockAfterOrder m d y t - ∑ j ∈ Finset.range m, d (t + j) ≤
      ∑ j ∈ Finset.range m, expiry m d y (t + j) := by
  have h := window_core m (fun i => preInv m d y (t + i)) (fun i => y (t + i))
    (fun i => d (t + i)) (fun i k => preInv_nonneg m d y _ k) (fun i => hd _) (fun i => rfl)
  simp only [add_zero] at h
  exact h


lemma gain_meas (m L : ℕ) (hm : 1 ≤ m) (s : ℝ) (j : ℕ) :
    Measurable (fun c : ℕ → ℝ => gain m L c s j) :=
  (pack_meas hm (fun k (c : ℕ → ℝ) => c (L - 1 - k)) (fun k => measurable_pi_apply _) s
    (L - j)).sub
    (pack_meas hm (fun k (c : ℕ → ℝ) => c (L - 1 - k)) (fun k => measurable_pi_apply _) s
      (L - (j + 1)))

/-- A function of a variable known at period i is independent of anything determined by the
demands of periods i, i + 1, …. -/
lemma indep_future_env {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 i] Y) {β : Type*} [MeasurableSpace β] {f : ℝ → β}
    (hf : Measurable f) {γ : Type*} [MeasurableSpace γ] {G : S.Ω → γ}
    (hG : ∀ M : MeasurableSpace S.Ω, (∀ j : ℕ, Measurable[M] (S.D (i + j))) → Measurable[M] G) :
    IndepFun (fun ω => f (Y ω)) G S.P := by
  have hAm : ∀ k, Measurable (augSeq S i Y k) := by
    intro k
    cases k with
    | zero => exact hY.mono (S.𝓕.le _) le_rfl
    | succ l => exact demand_meas S _
  have hind := indep_iSup_of_disjoint (fun k => (hAm k).comap_le) (augSeq_iIndep S i Y hY).iIndep
    (S := ({0} : Set ℕ)) (T := {k : ℕ | 1 ≤ k}) (Set.disjoint_left.2 fun a ha hb => by
      rw [Set.mem_singleton_iff] at ha
      rw [Set.mem_setOf_eq] at hb
      omega)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
  · have hle : MeasurableSpace.comap (augSeq S i Y 0) inferInstance ≤
        ⨆ k ∈ ({0} : Set ℕ), MeasurableSpace.comap (augSeq S i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ ({0} : Set ℕ)) =>
        MeasurableSpace.comap (augSeq S i Y k) inferInstance) 0 rfl
    refine le_trans ?_ hle
    exact (hf.comp (comap_measurable (augSeq S i Y 0))).comap_le
  · apply Measurable.comap_le
    apply hG
    intro j
    have hle : MeasurableSpace.comap (augSeq S i Y (j + 1)) inferInstance ≤
        ⨆ k ∈ {k : ℕ | 1 ≤ k}, MeasurableSpace.comap (augSeq S i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | 1 ≤ k}) =>
        MeasurableSpace.comap (augSeq S i Y k) inferInstance) (j + 1) (by simp)
    exact (comap_measurable (augSeq S i Y (j + 1))).mono hle le_rfl

/-! ### Clearing demands split the packing -/

/-- A demand of at least `s` splits the packing: windows containing that period have
nonpositive surplus. -/
lemma pack_clear (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ)
    (j L : ℕ) (hj : s ≤ d j) :
    packing m (j + 1 + L) d (fun _ => s) =
      packing m j d (fun _ => s) + packing m L (fun k => d (k + (j + 1))) (fun _ => s) := by
  apply le_antisymm
  · obtain ⟨J, hJ, e⟩ := packing_attained m (j + 1 + L) hm d (fun _ => s)
    have hJ' : (∀ i ∈ J, i + m ≤ j + 1 + L) ∧ ∀ i ∈ J, ∀ k ∈ J, i < k → i + m ≤ k := hJ
    rw [e, ← Finset.sum_filter_add_sum_filter_not J (fun i => i + m ≤ j),
      ← Finset.sum_filter_add_sum_filter_not (J.filter fun i => ¬ (i + m ≤ j))
        (fun i => j + 1 ≤ i)]
    have h1 : ∑ i ∈ J.filter (fun i => i + m ≤ j), windowSurplus m d (fun _ => s) i ≤
        packing m j d (fun _ => s) := by
      refine le_packing hm d _ ?_
      show (∀ i ∈ J.filter (fun i => i + m ≤ j), i + m ≤ j) ∧
        ∀ i ∈ J.filter (fun i => i + m ≤ j), ∀ k ∈ J.filter (fun i => i + m ≤ j),
          i < k → i + m ≤ k
      exact ⟨fun i hi => (Finset.mem_filter.1 hi).2, fun i hi k hk hik =>
        hJ'.2 i (Finset.mem_filter.1 hi).1 k (Finset.mem_filter.1 hk).1 hik⟩
    have hJ2mem : ∀ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i),
        i ∈ J ∧ j + 1 ≤ i := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      exact ⟨hi.1.1, hi.2⟩
    have h2 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i),
        windowSurplus m d (fun _ => s) i ≤
          packing m L (fun k => d (k + (j + 1))) (fun _ => s) := by
      have hinj : Set.InjOn (fun i => i - (j + 1))
          ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i) : Set ℕ) := by
        intro a ha b hb hab
        have ha2 := (hJ2mem a ha).2
        have hb2 := (hJ2mem b hb).2
        simp only at hab
        omega
      have hmem : ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
          (fun i => i - (j + 1)) ∈ windowCollections m L := by
        show (∀ i ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)), i + m ≤ L) ∧
          ∀ i ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)),
          ∀ k ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)), i < k → i + m ≤ k
        constructor
        · intro i hi
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          have ha1 := hJ'.1 a (hJ2mem a ha).1
          have ha2 := (hJ2mem a ha).2
          omega
        · intro i hi k hk hik
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
          have ha2 := (hJ2mem a ha).2
          have hb2 := (hJ2mem b hb).2
          have hab : a < b := by omega
          have := hJ'.2 a (hJ2mem a ha).1 b (hJ2mem b hb).1 hab
          omega
      have e2 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i),
          windowSurplus m d (fun _ => s) i =
          ∑ i ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)),
            windowSurplus m (fun k => d (k + (j + 1))) (fun _ => s) i := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi2 := (hJ2mem i hi).2
        simp only [windowSurplus]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        omega
      rw [e2]
      exact le_packing hm _ _ hmem
    have h3 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => ¬ (j + 1 ≤ i)),
        windowSurplus m d (fun _ => s) i ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      have hi1 : j < i + m := by omega
      have hi2 : i ≤ j := by omega
      simp only [windowSurplus]
      have hmem : j - i ∈ Finset.range m := Finset.mem_range.2 (by omega)
      have hle : d (i + (j - i)) ≤ ∑ k ∈ Finset.range m, d (i + k) :=
        Finset.single_le_sum (f := fun k => d (i + k)) (fun k _ => hd _) hmem
      rw [show i + (j - i) = j by omega] at hle
      linarith
    linarith
  · obtain ⟨J1, hJ1, e1⟩ := packing_attained m j hm d (fun _ => s)
    obtain ⟨J2, hJ2, e2⟩ := packing_attained m L hm (fun k => d (k + (j + 1))) (fun _ => s)
    have hJ1' : (∀ i ∈ J1, i + m ≤ j) ∧ ∀ i ∈ J1, ∀ k ∈ J1, i < k → i + m ≤ k := hJ1
    have hJ2' : (∀ i ∈ J2, i + m ≤ L) ∧ ∀ i ∈ J2, ∀ k ∈ J2, i < k → i + m ≤ k := hJ2
    have hdisj : Disjoint J1 (J2.image (fun i => i + (j + 1))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hb
      have := hJ1'.1 _ ha
      omega
    have hinj : Set.InjOn (fun i => i + (j + 1)) (J2 : Set ℕ) := by
      intro a _ b _ hab
      simp only at hab
      omega
    have hmem : J1 ∪ J2.image (fun i => i + (j + 1)) ∈ windowCollections m (j + 1 + L) := by
      show (∀ i ∈ J1 ∪ J2.image (fun i => i + (j + 1)), i + m ≤ j + 1 + L) ∧
        ∀ i ∈ J1 ∪ J2.image (fun i => i + (j + 1)), ∀ k ∈ J1 ∪ J2.image (fun i => i + (j + 1)),
          i < k → i + m ≤ k
      constructor
      · intro i hi
        rcases Finset.mem_union.1 hi with hi | hi
        · have := hJ1'.1 i hi
          omega
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          have := hJ2'.1 a ha
          omega
      · intro i hi k hk hik
        rcases Finset.mem_union.1 hi with hi | hi <;> rcases Finset.mem_union.1 hk with hk | hk
        · exact hJ1'.2 i hi k hk hik
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hk
          have := hJ1'.1 i hi
          omega
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hi
          have := hJ1'.1 k hk
          omega
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
          have := hJ2'.2 a ha b hb (by omega)
          omega
    have hle := le_packing hm d (fun _ => s) hmem
    rw [Finset.sum_union hdisj, Finset.sum_image hinj] at hle
    rw [e1, e2]
    refine le_trans (le_of_eq ?_) hle
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [windowSurplus]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega

/-- Forward gain at period `k`: the expiry of period `k` under base stock `s`. -/
noncomputable def fg (m : ℕ) (d : ℕ → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  packing m (k + 1) d (fun _ => s) - packing m k d (fun _ => s)

/-- After a clearing demand the forward gains restart. -/
lemma fg_reset (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) {j k : ℕ}
    (hjk : j < k) (hj : s ≤ d j) :
    fg m d s k = fg m (fun i => d (i + (j + 1))) s (k - j - 1) := by
  unfold fg
  have e1 := pack_clear m hm d hd s j (k - j) hj
  have e2 := pack_clear m hm d hd s j (k - j - 1) hj
  rw [show j + 1 + (k - j) = k + 1 by omega] at e1
  rw [show j + 1 + (k - j - 1) = k by omega] at e2
  rw [e1, e2, show k - j - 1 + 1 = k - j by omega]
  ring

/-- A clearing demand in periods `1, …, k` couples the gains of a path and of its shift. -/
lemma fg_couple (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hj : s ≤ d j) :
    fg m d s (k + 1) = fg m (fun i => d (i + 1)) s k := by
  rw [fg_reset m hm d hd s (show j < k + 1 by omega) hj,
    fg_reset m hm (fun i => d (i + 1)) (fun i => hd _) s (show j - 1 < k by omega)
      (by rw [Nat.sub_add_cancel hj1]; exact hj)]
  have e : (fun i => (fun i => d (i + 1)) (i + (j - 1 + 1))) = fun i => d (i + (j + 1)) := by
    funext i
    simp only
    congr 1
    omega
  rw [e, show k + 1 - j - 1 = k - (j - 1) - 1 by omega]

lemma fg_meas (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (k : ℕ) :
    Measurable (fun c : ℕ → ℝ => fg m c s k) :=
  (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply _) s (k + 1)).sub
    (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply _) s k)

/-! ### Expiry statistics converge -/

/-- Mean of `f` of the forward gain at period `k` under i.i.d. demand with law `μ`. -/
noncomputable def ak (μ : Measure ℝ) (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ c, f (fg m c s k) ∂(Measure.infinitePi fun _ : ℕ => μ)

lemma integral_path {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k : ℕ)
    (F : (ℕ → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (fun i => S.D (i + k) ω) ∂S.P = ∫ c, F c ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  rw [← demand_law_shift S k, integral_map
    (measurable_pi_lambda _ fun i => demand_meas S (i + k)).aemeasurable
    hF.aestronglyMeasurable]

lemma integral_path0 {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)
    (F : (ℕ → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (fun i => S.D i ω) ∂S.P = ∫ c, F c ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  simpa using integral_path S 0 F hF

lemma noclear_prob {μ : Measure ℝ} (S : DemandEnv μ) (s : ℝ) (k : ℕ) :
    S.P {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} = μ (Set.Iio s) ^ k := by
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (demand_iIndep S)) (Finset.Icc 1 k)
    (sets := fun _ => Set.Iio s) (fun _ _ => measurableSet_Iio)
  have e : {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} =
      ⋂ i ∈ Finset.Icc 1 k, S.D i ⁻¹' Set.Iio s := by
    ext ω
    simp
  have hi : ∀ i, S.P (S.D i ⁻¹' Set.Iio s) = μ (Set.Iio s) := fun i => by
    rw [← Measure.map_apply (demand_meas S i) measurableSet_Iio, S.law i]
  rw [e, h]
  simp [hi]

lemma noclear_meas {μ : Measure ℝ} (S : DemandEnv μ) (s : ℝ) (k : ℕ) :
    MeasurableSet {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} := by
  have e : {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} =
      ⋂ i ∈ Finset.Icc 1 k, S.D i ⁻¹' Set.Iio s := by
    ext ω
    simp
  rw [e]
  exact Finset.measurableSet_biInter _ fun i _ => demand_meas S i measurableSet_Iio

lemma int_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ} (hG : Measurable G) (B : ℝ) (h0 : ∀ ω, 0 ≤ G ω) (hB : ∀ ω, G ω ≤ B) :
    Integrable G P :=
  Integrable.of_bound hG.aestronglyMeasurable B (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
    exact hB ω)

lemma ak_couple {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (k : ℕ) :
    |ak μ m s f (k + 1) - ak μ m s f k| ≤ B * (μ (Set.Iio s)).toReal ^ k := by
  have hF : ∀ j, Measurable (fun c : ℕ → ℝ => f (fg m c s j)) := fun j =>
    hf.comp (fg_meas m hm s j)
  have hD : Measurable (fun ω (i : ℕ) => S.D i ω) :=
    measurable_pi_lambda _ fun i => demand_meas S i
  have hD1 : Measurable (fun ω (i : ℕ) => S.D (i + 1) ω) :=
    measurable_pi_lambda _ fun i => demand_meas S (i + 1)
  have e1 : ak μ m s f (k + 1) = ∫ ω, f (fg m (fun i => S.D i ω) s (k + 1)) ∂S.P :=
    (integral_path0 S _ (hF (k + 1))).symm
  have e2 : ak μ m s f k = ∫ ω, f (fg m (fun i => S.D (i + 1) ω) s k) ∂S.P :=
    (integral_path S 1 _ (hF k)).symm
  have i1 : Integrable (fun ω => f (fg m (fun i => S.D i ω) s (k + 1))) S.P :=
    int_bdd ((hF (k + 1)).comp hD) B (fun _ => hf0 _) (fun _ => hfB _)
  have i2 : Integrable (fun ω => f (fg m (fun i => S.D (i + 1) ω) s k)) S.P :=
    int_bdd ((hF k).comp hD1) B (fun _ => hf0 _) (fun _ => hfB _)
  have hA := noclear_meas S s k
  have hpt : ∀ᵐ ω ∂S.P, |f (fg m (fun i => S.D i ω) s (k + 1)) -
      f (fg m (fun i => S.D (i + 1) ω) s k)| ≤
        B * Set.indicator {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} 1 ω := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    by_cases hc : ∀ j ∈ Finset.Icc 1 k, S.D j ω < s
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} from hc),
        Pi.one_apply, mul_one, abs_le]
      have a1 := hf0 (fg m (fun i => S.D i ω) s (k + 1))
      have a2 := hfB (fg m (fun i => S.D i ω) s (k + 1))
      have a3 := hf0 (fg m (fun i => S.D (i + 1) ω) s k)
      have a4 := hfB (fg m (fun i => S.D (i + 1) ω) s k)
      constructor <;> linarith
    · push_neg at hc
      obtain ⟨j, hj, hjs⟩ := hc
      rw [Finset.mem_Icc] at hj
      have hcpl := fg_couple m hm (fun i => S.D i ω) hω s hj.1 hj.2 hjs
      have heq : f (fg m (fun i => S.D i ω) s (k + 1)) = f (fg m (fun i => S.D (i + 1) ω) s k) := by
        rw [hcpl]
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg ((hf0 0).trans (hfB 0)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [e1, e2, ← integral_sub i1 i2]
  calc |∫ ω, (f (fg m (fun i => S.D i ω) s (k + 1)) - f (fg m (fun i => S.D (i + 1) ω) s k))
        ∂S.P|
      ≤ ∫ ω, |f (fg m (fun i => S.D i ω) s (k + 1)) - f (fg m (fun i => S.D (i + 1) ω) s k)|
        ∂S.P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, B * Set.indicator {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} 1 ω ∂S.P :=
        integral_mono_ae (i1.sub i2).abs
          ((integrable_const (1 : ℝ)).indicator hA |>.const_mul B) hpt
    _ = B * (μ (Set.Iio s)).toReal ^ k := by
        rw [integral_const_mul, integral_indicator_one hA, Measure.real, noclear_prob,
          ENNReal.toReal_pow]

lemma ak_lim {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (hr : (μ (Set.Iio s)).toReal < 1) :
    ∃ L, Tendsto (ak μ m s f) atTop (nhds L) ∧
      ∀ k, |ak μ m s f k - L| ≤
        B * (μ (Set.Iio s)).toReal ^ k / (1 - (μ (Set.Iio s)).toReal) := by
  have hu : ∀ n, dist (ak μ m s f n) (ak μ m s f (n + 1)) ≤
      B * (μ (Set.Iio s)).toReal ^ n := by
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    exact ak_couple hμ S m hm s f hf B hf0 hfB n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hu)
  refine ⟨L, hL, fun k => ?_⟩
  have := dist_le_of_le_geometric_of_tendsto _ _ hr hu hL k
  rwa [Real.dist_eq] at this

lemma ak_nonneg (μ : Measure ℝ) (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) :
    0 ≤ ak μ m s f k :=
  integral_nonneg fun _ => hf0 _

/-! ### Reversal and the expiry frequency -/

/-- The permutation of periods that reverses the first `n` of them. -/
def rv (n k : ℕ) : ℕ := if k < n then n - 1 - k else k

lemma rv_inj (n : ℕ) : Function.Injective (rv n) := by
  intro a b h
  unfold rv at h
  split_ifs at h <;> omega

lemma law_rv {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (n : ℕ) :
    S.P.map (fun ω (k : ℕ) => S.D (rv n k) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  have hind : iIndepFun (fun k => S.D (rv n k)) S.P :=
    (demand_iIndep S).precomp (rv_inj n)
  refine (hind.map_fun_eq_infinitePi_map (fun k => demand_meas S (rv n k))).trans ?_
  congr 1
  funext k
  exact S.law (rv n k)

lemma gain_eq_fg (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) (ht : t < n) :
    gain m n d s t = fg m (fun k => d (rv n k)) s (n - 1 - t) := by
  unfold gain fg
  rw [show n - 1 - t + 1 = n - t by omega, show n - (t + 1) = n - 1 - t by omega]
  congr 1
  · exact packing_congr m _ _ fun k hk => by
      simp only [rev, rv, if_pos (show k < n by omega)]
  · exact packing_congr m _ _ fun k hk => by
      simp only [rev, rv, if_pos (show k < n by omega)]

/-- The backward gain at `t` has the law of the forward gain at `n - 1 - t`. -/
lemma integral_gain {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (n t : ℕ) (ht : t < n) :
    ∫ ω, f (gain m n (fun k => S.D k ω) s t) ∂S.P = ak μ m s f (n - 1 - t) := by
  simp_rw [gain_eq_fg m n _ s t ht]
  unfold ak
  rw [← law_rv S n, integral_map (f := fun c : ℕ → ℝ => f (fg m c s (n - 1 - t)))
    (measurable_pi_lambda _ fun i => demand_meas S (rv n i)).aemeasurable
    (hf.comp (fg_meas m hm s _)).aestronglyMeasurable]

lemma expiry_eq_fg (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (hs : 0 ≤ s)
    (t : ℕ) : expiry m d (fun _ => s) t = fg m d s t := by
  have h1 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) (t + 1)
  have h2 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) t
  rw [Finset.sum_range_succ] at h1
  unfold fg
  linarith

lemma fg_nonneg (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (hs : 0 ≤ s)
    (t : ℕ) : 0 ≤ fg m d s t := by
  rw [← expiry_eq_fg m hm d hd s hs t]
  exact expiry_nonneg m d _ t

noncomputable def ipos (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma ipos_meas : Measurable ipos :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma ipos_nonneg (x : ℝ) : 0 ≤ ipos x := by
  unfold ipos
  split_ifs <;> norm_num

lemma ipos_le (x : ℝ) : ipos x ≤ 1 := by
  unfold ipos
  split_ifs <;> norm_num

lemma prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Ω → ℝ) (hG : Measurable G) :
    P {ω | 0 < G ω} = ENNReal.ofReal (∫ ω, ipos (G ω) ∂P) := by
  have e : (fun ω => ipos (G ω)) = Set.indicator {ω | 0 < G ω} 1 := by
    funext ω
    by_cases h : 0 < G ω
    · simp [ipos, h]
    · simp [ipos, h]
  have hA : MeasurableSet {ω | 0 < G ω} := hG measurableSet_Ioi
  rw [e, integral_indicator_one hA, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma prob_expiry {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 ≤ s) (t : ℕ) :
    S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      ENNReal.ofReal (ak μ m s ipos t) := by
  have hae : ∀ᵐ ω ∂S.P, expiry m (fun k => S.D k ω) (fun _ => s) t =
      fg m (fun k => S.D k ω) s t := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω using expiry_eq_fg m hm _ hω s hs t
  have hset : S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      S.P {ω | 0 < fg m (fun k => S.D k ω) s t} := by
    refine measure_congr (hae.mono fun ω hω => ?_)
    show (0 < expiry m (fun k => S.D k ω) (fun _ => s) t) = (0 < fg m (fun k => S.D k ω) s t)
    rw [hω]
  have hD : Measurable (fun ω (i : ℕ) => S.D i ω) :=
    measurable_pi_lambda _ fun i => demand_meas S i
  rw [hset, prob_pos (fun ω => fg m (fun k => S.D k ω) s t) ((fg_meas m hm s t).comp hD)]
  unfold ak
  rw [← integral_path0 S (fun c => ipos (fg m c s t)) (ipos_meas.comp (fg_meas m hm s t))]

lemma cesaro_geom (a : ℕ → ℝ) (L C r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hC : 0 ≤ C)
    (h : ∀ k, |a k - L| ≤ C * r ^ k / (1 - r)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k) atTop (nhds L) := by
  have h1r : 0 < 1 - r := by linarith
  have hgeo : ∀ n, ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := fun n => by
    rw [← tsum_geometric_of_lt_one hr0 hr]
    exact (summable_geometric_of_lt_one hr0 hr).sum_le_tsum _ fun i _ => pow_nonneg hr0 i
  have hb : ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k - L| ≤ C / (1 - r) ^ 2 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k - L =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (a k - L) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_inv, abs_of_pos hn']
    have h2 : |∑ k ∈ Finset.range n, (a k - L)| ≤ C / (1 - r) ^ 2 := by
      calc |∑ k ∈ Finset.range n, (a k - L)| ≤ ∑ k ∈ Finset.range n, |a k - L| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, C / (1 - r) * r ^ k :=
            Finset.sum_le_sum fun k _ => by
              calc |a k - L| ≤ C * r ^ k / (1 - r) := h k
                _ = C / (1 - r) * r ^ k := by ring
        _ = C / (1 - r) * ∑ k ∈ Finset.range n, r ^ k := by rw [Finset.mul_sum]
        _ ≤ C / (1 - r) * (1 - r)⁻¹ := by gcongr; exact hgeo n
        _ = C / (1 - r) ^ 2 := by field_simp
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (a k - L)| ≤ (n : ℝ)⁻¹ * (C / (1 - r) ^ 2) := by
          gcongr
      _ = C / (1 - r) ^ 2 / n := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (eventually_atTop.2 ⟨1, fun n hn => by rw [Real.norm_eq_abs]; exact hb n hn⟩)
    (tendsto_const_div_atTop_nhds_zero_nat _)

lemma expFreq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 ≤ s) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ak μ m s ipos t) atTop
      (nhds L)) :
    expiryFrequency S m s = ENNReal.ofReal L := by
  unfold expiryFrequency
  have e : ∀ n : ℕ, (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n,
      S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ak μ m s ipos t) := by
    intro n
    simp_rw [prob_expiry hμ S m hm s hs]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => ak_nonneg μ m s ipos ipos_nonneg t)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  simp_rw [e]
  exact (ENNReal.tendsto_ofReal hL).limsup_eq

/-! ### Sufficiency -/

/-- Greedy covering with partial credit: positive backward gains are paid for by expiry, up to
the shortfall of the stock below `s` at the start of each covered window. -/
lemma greedy2 (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (Y E : ℕ → ℝ)
    (hE : ∀ t, 0 ≤ E t)
    (hwin : ∀ t, t + m ≤ L →
      Y t - ∑ j ∈ Finset.range m, d (t + j) ≤ ∑ j ∈ Finset.range m, E (t + j)) :
    ∀ a, ∑ t ∈ Finset.Ico a L, gain m L d s t ≤
      ∑ t ∈ Finset.Ico a L, (E t + ipos (gain m L d s t) * max 0 (s - Y t)) := by
  suffices H : ∀ k a, L - a ≤ k → ∑ t ∈ Finset.Ico a L, gain m L d s t ≤
      ∑ t ∈ Finset.Ico a L, (E t + ipos (gain m L d s t) * max 0 (s - Y t)) from
    fun a => H _ a le_rfl
  have hterm : ∀ t, 0 ≤ ipos (gain m L d s t) * max 0 (s - Y t) := fun t =>
    mul_nonneg (ipos_nonneg _) (le_max_left _ _)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    rcases le_or_gt L a with haL | haL
    · rw [Finset.Ico_eq_empty_of_le haL]
      simp
    · by_cases hc : 0 < gain m L d s a
      · obtain ⟨htm, hsum⟩ := gain_window m L hm d s a hc
        have h1 : a ≤ a + m := by omega
        rw [← Finset.sum_Ico_consecutive _ h1 htm, ← Finset.sum_Ico_consecutive _ h1 htm]
        have hB : ∑ t ∈ Finset.Ico a (a + m), gain m L d s t =
            s - ∑ j ∈ Finset.range m, d (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact hsum
        have hC : ∑ t ∈ Finset.Ico a (a + m), E t = ∑ j ∈ Finset.range m, E (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        have hD : ipos (gain m L d s a) * max 0 (s - Y a) ≤
            ∑ t ∈ Finset.Ico a (a + m), ipos (gain m L d s t) * max 0 (s - Y t) :=
          Finset.single_le_sum (f := fun t => ipos (gain m L d s t) * max 0 (s - Y t))
            (fun t _ => hterm t) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        have hpos : ipos (gain m L d s a) = 1 := by simp [ipos, hc]
        rw [hpos, one_mul] at hD
        have hW := hwin a htm
        have hrest := ih (L - (a + m)) (by omega) (a + m) le_rfl
        rw [Finset.sum_add_distrib, hC]
        have := le_max_right (0 : ℝ) (s - Y a)
        linarith
      · have h0 : gain m L d s a = 0 := by
          rcases (gain_nonneg m L hm d s a).lt_or_eq with h | h
          · exact absurd h hc
          · exact h.symm
        rw [Finset.sum_eq_sum_Ico_succ_bot haL, Finset.sum_eq_sum_Ico_succ_bot haL]
        have hrest := ih (L - (a + 1)) (by omega) (a + 1) le_rfl
        have := hterm a
        have := hE a
        linarith

/-- The newsvendor cost plus the net marginal saving bounds the mismatch at any stock. -/
lemma mism_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (y : ℝ) :
    mismatch μ h p (nvTarget μ h p) + (p - (p + h) * (μ (Set.Iio (nvTarget μ h p))).toReal) *
      max 0 (nvTarget μ h p - y) ≤ mismatch μ h p y := by
  rcases le_or_gt y (nvTarget μ h p) with hy | hy
  · have := mismatch_sub_ge μ hint hh.le hp.le y (nvTarget μ h p) _ measurableSet_Iio
      (fun x => sub_ge_Iio hh.le hp.le y (nvTarget μ h p) x)
    rw [max_eq_right (by linarith), Measure.real] at *
    nlinarith
  · rw [max_eq_left (by linarith), mul_zero, add_zero]
    exact nvCost_le_mismatch μ hμ hint hh hp y

lemma stock_nonneg' (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  stock_nonneg m d y t

/-- The future-dependence of a backward gain. -/
lemma gain_meas_env {μ : Measure ℝ} (S : DemandEnv μ) (m n : ℕ) (hm : 1 ≤ m) (s : ℝ) (t : ℕ)
    (M : MeasurableSpace S.Ω) (hM : ∀ j : ℕ, Measurable[M] (S.D (t + j))) :
    Measurable[M] (fun ω => gain m n (fun k => S.D k ω) s t) := by
  simp_rw [gain_future m n _ s t]
  exact (pack_meas hm (fun k ω => S.D (t + (n - 1 - t - k)) ω) (fun k => hM _) s _).sub
    (pack_meas hm (fun k ω => S.D (t + (n - 1 - t - k)) ω) (fun k => hM _) s _)

lemma cost_meas_env {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) (h p w : ℝ)
    (t : ℕ) : Measurable (fun ω => ENNReal.ofReal
      (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t)) := by
  have hY : Measurable (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) :=
    (meas_stock S π m t).mono (S.𝓕.le t) le_rfl
  have hE : Measurable (fun ω => expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) := by
    have h1 : Measurable[S.𝓕 (t + 1)] (fun ω => expiry m (fun k => S.D k ω)
        (fun k => π.y k ω) t) := by
      simp only [expiry, postInv]
      exact meas_leftover (fun j => meas_postOrder m
        (fun i => (meas_preInv S π m t i).mono (S.𝓕.mono (Nat.le_succ t)) le_rfl)
        ((π.adapted t).mono (S.𝓕.mono (Nat.le_succ t)) le_rfl) j) (S.meas t) 0
    exact h1.mono (S.𝓕.le _) le_rfl
  exact (((lossAt_meas2 h p).comp (hY.prodMk (demand_meas S t))).add
    (measurable_const.mul hE)).ennreal_ofReal

/-- Main inequality behind sufficiency, over a horizon of `n` periods. -/
lemma suff_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (L r : ℝ) (hr : r = (μ (Set.Iio (nvTarget μ h p))).toReal) (hr1 : r < 1)
    (hL0 : 0 ≤ L)
    (hbd : ∀ k, |ak μ m (nvTarget μ h p) ipos k - L| ≤ 1 * r ^ k / (1 - r))
    (hrate : w * L ≤ p - (p + h) * r) (S : DemandEnv μ) (π : Policy S) (n : ℕ) :
    ENNReal.ofReal (n * mismatch μ h p (nvTarget μ h p) +
        w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P) ≤
      (∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P) +
        ENNReal.ofReal (w * nvTarget μ h p / (1 - r) ^ 2) := by
  obtain ⟨hz0, -, hzlt⟩ := nvTarget_spec μ hμ hh hp
  have hr0 : 0 ≤ r := by rw [hr]; exact ENNReal.toReal_nonneg
  have h1r : 0 < 1 - r := by linarith
  have hrate0 : 0 ≤ p - (p + h) * r := le_trans (mul_nonneg hw hL0) hrate
  have hB0 : 0 ≤ mismatch μ h p (nvTarget μ h p) := nvCost_nonneg μ hh.le hp.le
  obtain ⟨z, hz⟩ : ∃ z, z = nvTarget μ h p := ⟨_, rfl⟩
  rw [← hz] at hbd hB0 hz0 hr ⊢
  -- measurability
  have hYm : ∀ t, Measurable
      (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) :=
    fun t => (meas_stock S π m t).mono (S.𝓕.le t) le_rfl
  have hGm : ∀ t, Measurable (fun ω => gain m n (fun k => S.D k ω) z t) := fun t =>
    gain_meas_env S m n hm z t _ fun j => demand_meas S (t + j)
  have hPm : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) :=
    pack_meas hm (fun k ω => S.D k ω) (fun k => demand_meas S k) z n
  have hPint : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) S.P :=
    pack_integrable hm (fun k ω => S.D k ω) (fun k => demand_meas S k)
      (fun k => demand_integrable hint S k) z n
  have hlossm : ∀ t, Measurable (fun ω => lossAt h p
      (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) := fun t =>
    (lossAt_meas2 h p).comp ((hYm t).prodMk (demand_meas S t))
  have hmaxm : ∀ t, Measurable (fun ω =>
      max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) := fun t =>
    measurable_const.max (measurable_const.sub (hYm t))
  have hIm : ∀ t, Measurable (fun ω =>
      ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
        ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t))) :=
    fun t => ((ipos_meas.comp (hGm t)).ennreal_ofReal).mul (hmaxm t).ennreal_ofReal
  -- the pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, (∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) +
        w * packing m n (fun k => S.D k ω) (fun _ => z) ≤
      (∑ t ∈ Finset.range n,
        periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) +
        w * ∑ t ∈ Finset.range n, ipos (gain m n (fun k => S.D k ω) z t) *
          max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    have hg := greedy2 m n hm (fun k => S.D k ω) z
      (fun t => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)
      (fun t => expiry m (fun k => S.D k ω) (fun k => π.y k ω) t)
      (fun t => expiry_nonneg m _ _ t)
      (fun t _ => window_env m _ _ hω t) 0
    rw [Nat.Ico_zero_eq_range, gain_sum m n hm _ z, Finset.sum_add_distrib] at hg
    have e1 : ∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t =
        ∑ t ∈ Finset.range n, lossAt h p
          (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω) +
        w * ∑ t ∈ Finset.range n, expiry m (fun k => S.D k ω) (fun k => π.y k ω) t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [e1]
    have := mul_le_mul_of_nonneg_left hg hw
    rw [mul_add] at this
    linarith
  -- integrate the pathwise inequality
  have hint1 := lintegral_mono_ae (hpath.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
  have hlossnn : ∀ t ω, 0 ≤ lossAt h p
      (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω) :=
    fun t ω => lossAt_nonneg hh.le hp.le _ _
  have hPnn : ∀ ω, 0 ≤ packing m n (fun k => S.D k ω) (fun _ => z) := fun ω =>
    pack_nonneg hm _ z n
  have hcnn : ∀ t ω, 0 ≤ periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t :=
    fun t ω => add_nonneg (hlossnn t ω) (mul_nonneg hw (expiry_nonneg m _ _ t))
  have himnn : ∀ t ω, 0 ≤ ipos (gain m n (fun k => S.D k ω) z t) *
      max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) := fun t ω =>
    mul_nonneg (ipos_nonneg _) (le_max_left _ _)
  -- left side
  have hLHS : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) +
        w * packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P =
      ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P +
      ENNReal.ofReal w * ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z))
        ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) +
        w * packing m n (fun k => S.D k ω) (fun _ => z)) =
        (∑ t ∈ Finset.range n, ENNReal.ofReal (lossAt h p
          (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω))) +
        ENNReal.ofReal w * ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hlossnn t ω)
        (mul_nonneg hw (hPnn ω)), ENNReal.ofReal_sum_of_nonneg fun t _ => hlossnn t ω,
        ENNReal.ofReal_mul hw]
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ => (hlossm t).ennreal_ofReal),
      lintegral_finsetSum _ fun t _ => (hlossm t).ennreal_ofReal,
      lintegral_const_mul _ hPm.ennreal_ofReal]
  -- right side
  have hRHS : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n,
        periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) +
        w * ∑ t ∈ Finset.range n, ipos (gain m n (fun k => S.D k ω) z t) *
          max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) ∂S.P =
      (∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P) +
      ENNReal.ofReal w * ∑ t ∈ Finset.range n, ∫⁻ ω,
        ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
          ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
            (fun k => π.y k ω) t)) ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n,
        periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) +
        w * ∑ t ∈ Finset.range n, ipos (gain m n (fun k => S.D k ω) z t) *
          max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) =
        (∑ t ∈ Finset.range n,
          ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t)) +
        ENNReal.ofReal w * ∑ t ∈ Finset.range n,
          ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
            ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
              (fun k => π.y k ω) t)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hcnn t ω)
        (mul_nonneg hw (Finset.sum_nonneg fun t _ => himnn t ω)),
        ENNReal.ofReal_sum_of_nonneg fun t _ => hcnn t ω, ENNReal.ofReal_mul hw,
        ENNReal.ofReal_sum_of_nonneg fun t _ => himnn t ω]
      congr 2
      refine Finset.sum_congr rfl fun t _ => ?_
      exact ENNReal.ofReal_mul (ipos_nonneg _)
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ =>
        (cost_meas_env S π m h p w t)),
      lintegral_const_mul _ (Finset.measurable_sum _ fun t _ => hIm t),
      lintegral_finsetSum _ fun t _ => hIm t]
  rw [hLHS, hRHS] at hint1
  -- the mismatch part
  have hmis : ∀ t, ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal (p - (p + h) * r) *
      ∫⁻ ω, ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
        (fun k => π.y k ω) t)) ∂S.P ≤
      ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P := by
    intro t
    have hind : IndepFun (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)
        (S.D t) S.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (S.indep t).symm (meas_stock S π m t).comap_le
    have h1 := lintegral_indep (hYm t) (demand_meas S t) hind _
      (lossAt_meas2 h p).ennreal_ofReal
    rw [S.law t] at h1
    rw [h1, ← lintegral_const_mul _ (hmaxm t).ennreal_ofReal]
    have hc : ENNReal.ofReal (mismatch μ h p z) = ∫⁻ _ω, ENNReal.ofReal (mismatch μ h p z) ∂S.P := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hc, ← lintegral_add_left measurable_const]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [mismatch_lintegral μ hint hh.le hp.le, ← ENNReal.ofReal_mul hrate0,
      ← ENNReal.ofReal_add hB0 (mul_nonneg hrate0 (le_max_left _ _))]
    apply ENNReal.ofReal_le_ofReal
    have := mism_lower μ hμ hint hh hp
      (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)
    rw [← hz, ← hr] at this
    linarith
  -- the gain part
  have hprod : ∀ t ∈ Finset.range n, ∫⁻ ω,
      ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
        ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t)) ∂S.P ≤
      ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * ∫⁻ ω, ENNReal.ofReal
        (max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) ∂S.P := by
    intro t ht
    have ht' : t < n := Finset.mem_range.1 ht
    have hind : IndepFun (fun ω => max 0 (z - stockAfterOrder m (fun k => S.D k ω)
        (fun k => π.y k ω) t)) (fun ω => gain m n (fun k => S.D k ω) z t) S.P :=
      indep_future_env S t _ (meas_stock S π m t) (f := fun y => max 0 (z - y))
        (measurable_const.max (measurable_const.sub measurable_id))
        (fun M hM => gain_meas_env S m n hm z t M hM)
    have hind2 : IndepFun (fun ω => ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)))
        (fun ω => ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t))) S.P :=
      hind.symm.comp (ENNReal.measurable_ofReal.comp ipos_meas) ENNReal.measurable_ofReal
    have hIp : Measurable (fun ω => ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t))) :=
      (ipos_meas.comp (hGm t)).ennreal_ofReal
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      hIp (hmaxm t).ennreal_ofReal hind2
    simp only [Pi.mul_apply] at hmul
    rw [hmul]
    gcongr
    have hGi : Integrable (fun ω => ipos (gain m n (fun k => S.D k ω) z t)) S.P :=
      int_bdd (ipos_meas.comp (hGm t)) 1 (fun _ => ipos_nonneg _) (fun _ => ipos_le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun _ => ipos_nonneg _),
      integral_gain S m hm z ipos ipos_meas n t ht']
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨-, h2⟩ := abs_le.1 (hbd (n - 1 - t))
    rw [one_mul] at h2
    linarith
  -- each shortfall is at most z
  have hXle : ∀ t, ∫⁻ ω, ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
      (fun k => π.y k ω) t)) ∂S.P ≤ ENNReal.ofReal z := by
    intro t
    calc ∫⁻ ω, ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t)) ∂S.P ≤ ∫⁻ _ω, ENNReal.ofReal z ∂S.P := by
          apply lintegral_mono
          intro ω
          apply ENNReal.ofReal_le_ofReal
          have := stock_nonneg m (fun k => S.D k ω) (fun k => π.y k ω) t
          exact max_le hz0 (by linarith)
      _ = ENNReal.ofReal z := by rw [lintegral_const, measure_univ, mul_one]
  -- combine
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ≥0∞, X = fun t => ∫⁻ ω, ENNReal.ofReal
      (max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) ∂S.P := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P :=
    ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : ℝ≥0∞, Pl = ∫⁻ ω, ENNReal.ofReal
      (packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P := ⟨_, rfl⟩
  have hmis' : ∀ t, ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal (p - (p + h) * r) * X t ≤
      ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P := by
    intro t
    rw [hX]
    exact hmis t
  have hprod' : ∀ t ∈ Finset.range n, ∫⁻ ω,
      ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
        ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t)) ∂S.P ≤
      ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := by
    intro t ht
    rw [hX]
    exact hprod t ht
  have hXle' : ∀ t, X t ≤ ENNReal.ofReal z := fun t => by rw [hX]; exact hXle t
  rw [← hA, ← hPl] at hint1
  have key1 : (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) +
      ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t + ENNReal.ofReal w * Pl ≤
      A + ENNReal.ofReal w * ∑ t ∈ Finset.range n,
        ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := by
    calc (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) +
          ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t + ENNReal.ofReal w * Pl
        = ∑ t ∈ Finset.range n, (ENNReal.ofReal (mismatch μ h p z) +
            ENNReal.ofReal (p - (p + h) * r) * X t) + ENNReal.ofReal w * Pl := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
            (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P +
          ENNReal.ofReal w * Pl := by
          gcongr with t ht
          exact hmis' t
      _ ≤ _ := hint1
      _ ≤ A + ENNReal.ofReal w * ∑ t ∈ Finset.range n,
            ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := by
          gcongr with t ht
          exact hprod' t ht
  have hgeo : ∑ t ∈ Finset.range n, r ^ (n - 1 - t) / (1 - r) ≤ 1 / (1 - r) ^ 2 := by
    have e : ∑ t ∈ Finset.range n, r ^ (n - 1 - t) / (1 - r) =
        ∑ k ∈ Finset.range n, r ^ k / (1 - r) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      congr 2
      omega
    rw [e, ← Finset.sum_div]
    have hg : ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun i _ => pow_nonneg hr0 i
    rw [div_le_iff₀ h1r]
    calc ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := hg
      _ = 1 / (1 - r) ^ 2 * (1 - r) := by field_simp
  have key2 : ENNReal.ofReal w * ∑ t ∈ Finset.range n,
      ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t ≤
      ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
        ENNReal.ofReal (w * z / (1 - r) ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range n, ENNReal.ofReal w *
          (ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t)
        ≤ ∑ t ∈ Finset.range n, (ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal (w * z * (r ^ (n - 1 - t) / (1 - r)))) := by
          gcongr with t ht
          have he : 0 ≤ r ^ (n - 1 - t) / (1 - r) := div_nonneg (pow_nonneg hr0 _) h1r.le
          rw [← mul_assoc, ← ENNReal.ofReal_mul hw, mul_add,
            ENNReal.ofReal_add (mul_nonneg hw hL0) (mul_nonneg hw he), add_mul]
          refine add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrate) zero_le) ?_
          · calc ENNReal.ofReal (w * (r ^ (n - 1 - t) / (1 - r))) * X t
                ≤ ENNReal.ofReal (w * (r ^ (n - 1 - t) / (1 - r))) * ENNReal.ofReal z := by
                  gcongr
                  exact hXle' t
              _ = ENNReal.ofReal (w * z * (r ^ (n - 1 - t) / (1 - r))) := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg hw he)]
                  ring_nf
      _ = ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal (∑ t ∈ Finset.range n, w * z * (r ^ (n - 1 - t) / (1 - r))) := by
          rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun t _ =>
            mul_nonneg (mul_nonneg hw hz0) (div_nonneg (pow_nonneg hr0 _) h1r.le)]
      _ ≤ _ := by
          gcongr
          rw [← Finset.mul_sum]
          calc w * z * ∑ t ∈ Finset.range n, r ^ (n - 1 - t) / (1 - r)
              ≤ w * z * (1 / (1 - r) ^ 2) := by gcongr
            _ = w * z / (1 - r) ^ 2 := by ring
  have hCfin : ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun t _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hXle' t)
  have key3 : (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal w * Pl ≤
      A + ENNReal.ofReal (w * z / (1 - r) ^ 2) := by
    refine ENNReal.le_of_add_le_add_left hCfin ?_
    calc ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
          ((n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal w * Pl)
        = (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) +
          ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal w * Pl := by ring
      _ ≤ A + ENNReal.ofReal w * ∑ t ∈ Finset.range n,
            ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := key1
      _ ≤ A + (∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal (w * z / (1 - r) ^ 2)) := by gcongr
      _ = ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            (A + ENNReal.ofReal (w * z / (1 - r) ^ 2)) := by ring
  have hIP : ENNReal.ofReal (∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) = Pl := by
    rw [hPl]
    exact ofReal_integral_eq_lintegral_ofReal hPint (ae_of_all _ hPnn)
  have hPI0 : 0 ≤ ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P :=
    integral_nonneg hPnn
  rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hB0) (mul_nonneg hw hPI0),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hw, hIP]
  rw [hA] at key3
  exact key3

/-! ### From finite horizons to long-run averages -/

lemma le_limsup_of_lower (A : ℕ → ℝ≥0∞) (c : ℕ → ℝ) (c0 K : ℝ)
    (hc : Tendsto c atTop (nhds c0))
    (h : ∀ n : ℕ, ENNReal.ofReal (n * c n) ≤ A n + ENNReal.ofReal K) :
    ENNReal.ofReal c0 ≤ limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  have h1 : ∀ᶠ n in atTop, c0 - ε / 2 < c n :=
    hc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / ε)
  have h2 : ∀ᶠ n : ℕ in atTop, N + 1 ≤ n := eventually_ge_atTop _
  rw [← tsub_le_iff_right]
  refine le_limsup_of_frequently_le ((h1.and h2).mono fun n hn => ?_).frequently
    (by isBoundedDefault)
  obtain ⟨hn1, hn2⟩ := hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [tsub_le_iff_right]
  have e1 : ENNReal.ofReal (c n) = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * c n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  have e2 : (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal K ≤ ENNReal.ofReal (ε / 2) := by
    rw [ENNReal.inv_mul_le_iff hn0 hnt, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_le_ofReal
    have : 2 * K / ε < n := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega))
    rw [div_lt_iff₀ hε'] at this
    nlinarith
  calc ENNReal.ofReal c0 ≤ ENNReal.ofReal (c n + ε / 2) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (c n) + ENNReal.ofReal (ε / 2) := ENNReal.ofReal_add_le
    _ = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * c n) + ENNReal.ofReal (ε / 2) := by rw [e1]
    _ ≤ (n : ℝ≥0∞)⁻¹ * (A n + ENNReal.ofReal K) + ENNReal.ofReal (ε / 2) := by
        gcongr
        exact h n
    _ = (n : ℝ≥0∞)⁻¹ * A n + (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal K + ENNReal.ofReal (ε / 2) := by
        rw [mul_add]
    _ ≤ (n : ℝ≥0∞)⁻¹ * A n + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = (n : ℝ≥0∞)⁻¹ * A n + ε := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_coe_nnreal]

lemma pack_mono (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) {n n' : ℕ} (hn : n ≤ n') :
    packing m n d y ≤ packing m n' d y := by
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm d y
  rw [e]
  refine le_packing hm d y ?_
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  exact ⟨fun i hi => le_trans (hJ'.1 i hi) hn, hJ'.2⟩

/-- Positive expiry in period `k` needs a complete lifetime window ending at `k` whose demand
falls short of the base stock. -/
lemma fg_pos_window (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (k : ℕ)
    (hpos : 0 < fg m d s k) :
    m ≤ k + 1 ∧ ∑ j ∈ Finset.range m, d (k + 1 - m + j) < s := by
  unfold fg at hpos
  rcases Nat.lt_or_ge (k + 1) m with hk | hk
  · rw [(packing_recursion m hm d).1 _ (k + 1) hk,
      (packing_recursion m hm d).1 _ k (by omega)] at hpos
    simp at hpos
  · refine ⟨hk, ?_⟩
    have e := (packing_recursion m hm d).2.1 (fun _ => s) (k + 1) hk
    rw [show k + 1 - 1 = k by omega] at e
    have hmono := pack_mono m hm d (fun _ => s) (show k + 1 - m ≤ k by omega)
    have e2 : packing m (k + 1) d (fun _ => s) = packing m (k + 1 - m) d (fun _ => s) +
        windowSurplus m d (fun _ => s) (k + 1 - m) := by
      rw [e]
      apply max_eq_right
      by_contra hne
      push_neg at hne
      rw [e, max_eq_left hne.le] at hpos
      linarith
    simp only [windowSurplus] at e2
    linarith

lemma ak_le_short {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (s : ℝ) (k : ℕ) :
    ak μ m s ipos k ≤ (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s}).toReal := by
  unfold ak
  rw [← integral_path0 S (fun c => ipos (fg m c s k)) (ipos_meas.comp (fg_meas m hm s k))]
  have hZm : ∀ a : ℕ, Measurable (fun ω => ∑ j ∈ Finset.range m, S.D (j + a) ω) := fun a =>
    Finset.measurable_sum _ fun j _ => demand_meas S (j + a)
  have hset : ∀ a : ℕ, S.P {ω | ∑ j ∈ Finset.range m, S.D (j + a) ω < s} =
      (Measure.infinitePi fun _ : ℕ => μ) {c | ∑ j ∈ Finset.range m, c j < s} := by
    intro a
    have hA : MeasurableSet {c : ℕ → ℝ | ∑ j ∈ Finset.range m, c j < s} :=
      measurableSet_lt (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        measurable_const
    rw [← demand_law_shift S a, Measure.map_apply
      (measurable_pi_lambda _ fun i => demand_meas S (i + a)) hA]
    rfl
  have h0 : S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s} =
      (Measure.infinitePi fun _ : ℕ => μ) {c | ∑ j ∈ Finset.range m, c j < s} := by
    simpa using hset 0
  rcases Nat.lt_or_ge (k + 1) m with hk | hk
  · have hz : ∀ ω, ipos (fg m (fun i => S.D i ω) s k) = 0 := fun ω => by
      unfold ipos
      rw [if_neg]
      intro h
      exact absurd (fg_pos_window m hm _ s k h).1 (by omega)
    simp only [hz, integral_zero]
    exact ENNReal.toReal_nonneg
  · have hB : MeasurableSet {ω | ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s} :=
      measurableSet_lt (hZm _) measurable_const
    have hle : ∀ ω, ipos (fg m (fun i => S.D i ω) s k) ≤
        Set.indicator {ω | ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s} 1 ω := by
      intro ω
      unfold ipos
      split_ifs with hp
      · obtain ⟨-, hw⟩ := fg_pos_window m hm _ s k hp
        rw [Set.indicator_of_mem]
        · rfl
        · show ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s
          simpa [add_comm] using hw
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    calc ∫ ω, ipos (fg m (fun i => S.D i ω) s k) ∂S.P
        ≤ ∫ ω, Set.indicator {ω | ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s} 1 ω
          ∂S.P :=
          integral_mono (int_bdd (ipos_meas.comp ((fg_meas m hm s k).comp
            (measurable_pi_lambda _ fun i => demand_meas S i))) 1 (fun _ => ipos_nonneg _)
            (fun _ => ipos_le _)) ((integrable_const (1 : ℝ)).indicator hB) hle
      _ = (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s}).toReal := by
          rw [integral_indicator_one hB, Measure.real, hset, h0]

/-- Sufficiency: with `w b(z) ≤ p - (p + h) P(D < z)`, no policy beats the newsvendor target. -/
lemma suff {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (L r : ℝ) (hr : r = (μ (Set.Iio (nvTarget μ h p))).toReal) (hr1 : r < 1)
    (hL0 : 0 ≤ L)
    (hbd : ∀ k, |ak μ m (nvTarget μ h p) ipos k - L| ≤ 1 * r ^ k / (1 - r))
    (hrate : w * L ≤ p - (p + h) * r) (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ c, packing m n c (fun _ => nvTarget μ h p)
      ∂(Measure.infinitePi fun _ : ℕ => μ)) / n) atTop (nhds W))
    (S : DemandEnv μ) (π : Policy S) :
    ENNReal.ofReal (mismatch μ h p (nvTarget μ h p) + w * W) ≤ avgCost S m h p w π.y := by
  have hI : ∀ n, ∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P =
      ∫ c, packing m n c (fun _ => nvTarget μ h p) ∂(Measure.infinitePi fun _ : ℕ => μ) :=
    fun n => integral_path0 S (fun c => packing m n c (fun _ => nvTarget μ h p))
      (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply k) _ n)
  unfold avgCost
  refine le_limsup_of_lower _ (fun n => mismatch μ h p (nvTarget μ h p) +
    w * ((∫ c, packing m n c (fun _ => nvTarget μ h p)
      ∂(Measure.infinitePi fun _ : ℕ => μ)) / n)) _ (w * nvTarget μ h p / (1 - r) ^ 2)
    (tendsto_const_nhds.add (hW.const_mul w)) (fun n => ?_)
  have hb := suff_bound hμ hint m hm hh hp hw L r hr hr1 hL0 hbd hrate S π n
  rw [hI] at hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    convert hb using 2
    field_simp

/-! ### Necessity: pathwise facts for the perturbed policy -/

lemma gain_dual (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) (ht : t + m ≤ L) :
    s - ∑ j ∈ Finset.range m, d (t + j) ≤ ∑ j ∈ Finset.range m, gain m L d s (t + j) := by
  have hlt : m ≤ L - t := by omega
  have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) hlt
  have hge : packing m (L - t - m) (rev L d) (fun _ => s) +
      windowSurplus m (rev L d) (fun _ => s) (L - t - m) ≤
        packing m (L - t) (rev L d) (fun _ => s) := by
    rw [e]
    exact le_max_right _ _
  have htel : ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      packing m (L - t) (rev L d) (fun _ => s) -
        packing m (L - (t + m)) (rev L d) (fun _ => s) := by
    have h1 := Finset.sum_range_sub' (fun j => packing m (L - (t + j)) (rev L d) (fun _ => s)) m
    simp only [add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gain, Nat.add_assoc]
  have e5 : ∑ j ∈ Finset.range m, rev L d (L - t - m + j) =
      ∑ j ∈ Finset.range m, d (t + j) := by
    rw [← Finset.sum_range_reflect (fun j => d (t + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (L - 1 - (L - t - m + j)) = d (t + (m - 1 - j))
    congr 1
    omega
  rw [htel, show L - (t + m) = L - t - m by omega]
  simp only [windowSurplus] at hge
  rw [e5] at hge
  linarith

lemma sum_windows_le (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) (f : ℕ → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ i ∈ J, ∑ k ∈ Finset.range m, f (i + k) ≤ ∑ a ∈ Finset.range n, f a := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have e : ∀ i, ∑ k ∈ Finset.range m, f (i + k) = ∑ a ∈ Finset.Ico i (i + m), f a := fun i => by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp_rw [e]
  have hdisj : (J : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico i (i + m)) := by
    intro i hi j hj hij
    show Disjoint (Finset.Ico i (i + m)) (Finset.Ico j (j + m))
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_Ico] at ha hb
    rcases lt_or_gt_of_ne hij with h | h
    · have := hJ'.2 i hi j hj h
      omega
    · have := hJ'.2 j hj i hi h
      omega
  rw [← Finset.sum_biUnion hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, hi, ha⟩ := ha
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_range]
    have := hJ'.1 i hi
    omega
  · intro a _ _
    exact hf a

/-- Lowering the request by `u` on the first day of each clearing cycle lowers the packing value
by at least `min u` of the backward gain on those days. -/
lemma pack_pert_le (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (z u : ℝ)
    (hu : 0 ≤ u) (σ : ℕ → ℝ) (hσ01 : ∀ t, σ t = 0 ∨ σ t = 1)
    (hσ : ∀ t, σ (t + 1) = 1 → z ≤ d t) :
    packing m n d (fun t => z - u * σ t) ≤
      ∑ a ∈ Finset.range n, (gain m n d z a - σ a * min u (gain m n d z a)) := by
  have hG0 : ∀ a, 0 ≤ gain m n d z a := fun a => gain_nonneg m n hm d z a
  have hG'0 : ∀ a, 0 ≤ gain m n d z a - σ a * min u (gain m n d z a) := fun a => by
    rcases hσ01 a with h | h <;> rw [h]
    · simp only [zero_mul, sub_zero]
      exact hG0 a
    · have := min_le_right u (gain m n d z a)
      linarith
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun t => z - u * σ t)
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [e]
  have hwin : ∀ i ∈ J, windowSurplus m d (fun t => z - u * σ t) i ≤
      ∑ k ∈ Finset.range m,
        (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) := by
    intro i hi
    have him := hJ'.1 i hi
    have hdual := gain_dual m n hm d z i him
    have hσi : 0 ≤ σ i := by rcases hσ01 i with h | h <;> rw [h] <;> norm_num
    simp only [windowSurplus]
    by_cases hA : ∃ k ∈ Finset.Ico 1 m, σ (i + k) = 1
    · obtain ⟨k, hk, hσk⟩ := hA
      rw [Finset.mem_Ico] at hk
      have hdk : z ≤ d (i + (k - 1)) :=
        hσ (i + (k - 1)) (by rw [show i + (k - 1) + 1 = i + k by omega]; exact hσk)
      have hsum : d (i + (k - 1)) ≤ ∑ j ∈ Finset.range m, d (i + j) :=
        Finset.single_le_sum (f := fun j => d (i + j)) (fun j _ => hd _)
          (Finset.mem_range.2 (by omega))
      have h1 : 0 ≤ u * σ i := mul_nonneg hu hσi
      have h2 : 0 ≤ ∑ k ∈ Finset.range m,
          (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) :=
        Finset.sum_nonneg fun k _ => hG'0 (i + k)
      linarith
    · push_neg at hA
      have hsplit : ∑ k ∈ Finset.range m,
          (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) =
          ∑ k ∈ Finset.range m, gain m n d z (i + k) - σ i * min u (gain m n d z i) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k hk hk0
          have h0 : σ (i + k) = 0 := (hσ01 (i + k)).resolve_right
            (hA k (Finset.mem_Ico.2 ⟨by omega, Finset.mem_range.1 hk⟩))
          rw [h0, zero_mul]
        · intro h
          exact absurd (Finset.mem_range.2 (by omega)) h
      rw [hsplit]
      have h3 : σ i * min u (gain m n d z i) ≤ u * σ i := by
        rcases hσ01 i with h | h <;> rw [h]
        · simp
        · simp only [one_mul, mul_one]
          exact min_le_left _ _
      linarith
  calc ∑ i ∈ J, windowSurplus m d (fun t => z - u * σ t) i
      ≤ ∑ i ∈ J, ∑ k ∈ Finset.range m,
          (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) :=
        Finset.sum_le_sum hwin
    _ ≤ ∑ a ∈ Finset.range n, (gain m n d z a - σ a * min u (gain m n d z a)) :=
        sum_windows_le m n J hJ (fun a => gain m n d z a - σ a * min u (gain m n d z a)) hG'0

lemma stock_eq_max (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) := by
  unfold stockAfterOrder postInv postOrder
  have e : ∀ k ∈ Finset.range m, (if k = m - 1 then preInv m d y t k +
      max 0 (y t - ∑ j ∈ Finset.range m, preInv m d y t j) else preInv m d y t k) =
      preInv m d y t k + (if k = m - 1 then
        max 0 (y t - ∑ j ∈ Finset.range m, preInv m d y t j) else 0) := by
    intro k _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 (by omega))]
  rcases le_total (y t) (∑ j ∈ Finset.range m, preInv m d y t j) with h | h
  · rw [max_eq_left (by linarith), max_eq_left h]
    ring
  · rw [max_eq_right (by linarith), max_eq_right h]
    ring

lemma carry_next_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) (hd : 0 ≤ d t) :
    ∑ k ∈ Finset.range m, preInv m d y (t + 1) k ≤ max 0 (stockAfterOrder m d y t - d t) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hv : ∀ k, 0 ≤ postInv (m' + 1) d y t k := postOrder_nonneg (preInv_nonneg _ d y t) _
  have hsl := sum_leftover hv hd (m' + 1)
  have e1 : ∑ k ∈ Finset.range (m' + 1), preInv (m' + 1) d y (t + 1) k =
      ∑ k ∈ Finset.range m', leftover (postInv (m' + 1) d y t) (d t) (k + 1) := by
    rw [Finset.sum_range_succ]
    have hlast : preInv (m' + 1) d y (t + 1) m' = 0 := by
      show ageStock (m' + 1) (postOrder (m' + 1) (preInv (m' + 1) d y t) (y t)) (d t) m' = 0
      rw [ageStock, if_neg (by omega)]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    show ageStock (m' + 1) (postOrder (m' + 1) (preInv (m' + 1) d y t) (y t)) (d t) k = _
    rw [ageStock, if_pos (by omega)]
    rfl
  have e2 : ∑ k ∈ Finset.range (m' + 1), leftover (postInv (m' + 1) d y t) (d t) k =
      leftover (postInv (m' + 1) d y t) (d t) 0 +
        ∑ k ∈ Finset.range m', leftover (postInv (m' + 1) d y t) (d t) (k + 1) :=
    by rw [Finset.sum_range_succ']; ring
  have h0 := leftover_nonneg hv (d t) 0
  rw [e1]
  have hst : stockAfterOrder (m' + 1) d y t = ∑ k ∈ Finset.range (m' + 1), postInv (m' + 1) d y t k :=
    rfl
  rw [hst, ← hsl]
  linarith

/-- The perturbed request: `z - u` on the first day of each clearing cycle and `z` otherwise. -/
noncomputable def sigd (z : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ind z (d t)

lemma sigd_01 (z : ℝ) (d : ℕ → ℝ) (t : ℕ) : sigd z d t = 0 ∨ sigd z d t = 1 := by
  cases t with
  | zero => right; rfl
  | succ t =>
    show ind z (d t) = 0 ∨ ind z (d t) = 1
    unfold ind
    split_ifs
    · right; rfl
    · left; rfl

lemma sigd_clear (z : ℝ) (d : ℕ → ℝ) (t : ℕ) (h : sigd z d (t + 1) = 1) : z ≤ d t := by
  change ind z (d t) = 1 at h
  unfold ind at h
  split_ifs at h with hz
  · exact hz
  · norm_num at h

/-- Under the perturbed policy the store always reaches its request. -/
lemma pert_stock (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (z u : ℝ) (hu : 0 ≤ u)
    (huz : u ≤ z) (t : ℕ) :
    stockAfterOrder m d (fun k => z - u * sigd z d k) t = z - u * sigd z d t := by
  have hy : ∀ k, 0 ≤ z - u * sigd z d k ∧ z - u * sigd z d k ≤ z := fun k => by
    rcases sigd_01 z d k with h | h <;> rw [h] <;> constructor <;> nlinarith
  have hinv : ∀ t, ∑ k ∈ Finset.range m, preInv m d (fun k => z - u * sigd z d k) t k ≤
      z - u * sigd z d t := by
    intro t
    induction t with
    | zero => simp only [preInv, Finset.sum_const_zero]; exact (hy 0).1
    | succ t ih =>
      have hc := carry_next_le m hm d (fun k => z - u * sigd z d k) t (hd t)
      rw [stock_eq_max m hm, max_eq_right ih] at hc
      rcases sigd_01 z d (t + 1) with h | h
      · rw [h, mul_zero, sub_zero]
        refine hc.trans (max_le (by linarith [hy t]) ?_)
        have := (hy t).2
        linarith [hd t]
      · have hzd := sigd_clear z d t h
        rw [h, mul_one]
        refine hc.trans ?_
        rw [max_eq_left (by linarith [(hy t).2])]
        linarith
  rw [stock_eq_max m hm, max_eq_right (hinv t)]

/-! ### Necessity: the cost of the perturbed policy -/

/-- Request `z - u` on the first day of each clearing cycle and `z` on every other day. -/
noncomputable def pertPolicy {μ : Measure ℝ} (S : DemandEnv μ) (z u : ℝ) : Policy S where
  y t ω := z - u * sigd z (fun k => S.D k ω) t
  adapted t := by
    cases t with
    | zero =>
      show Measurable[S.𝓕 0] (fun _ => z - u * 1)
      exact measurable_const
    | succ t =>
      show Measurable[S.𝓕 (t + 1)] (fun ω => z - u * ind z (S.D t ω))
      exact measurable_const.sub (measurable_const.mul ((measurable_ind z).comp (S.meas t)))

noncomputable def fmin (u x : ℝ) : ℝ := min u (max 0 x)

lemma fmin_meas (u : ℝ) : Measurable (fmin u) :=
  measurable_const.min (measurable_const.max measurable_id)

lemma sig_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (t : ℕ) :
    Measurable (fun ω => sigd z (fun k => S.D k ω) t) := by
  cases t with
  | zero => exact measurable_const
  | succ t => exact (measurable_ind z).comp (demand_meas S t)

lemma lint_sig {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) t) ∂S.P = μ (Set.Ici z) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have e : (fun ω => ENNReal.ofReal (sigd z (fun k => S.D k ω) (t' + 1))) =
      Set.indicator (S.D t' ⁻¹' Set.Ici z) 1 := by
    funext ω
    show ENNReal.ofReal (ind z (S.D t' ω)) = _
    by_cases hz : z ≤ S.D t' ω
    · simp [ind, hz, Set.indicator_apply]
    · simp [ind, hz, Set.indicator_apply]
  rw [e, lintegral_indicator_one (demand_meas S t' measurableSet_Ici),
    ← Measure.map_apply (demand_meas S t') measurableSet_Ici, S.law t']

lemma pert_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (u : ℝ) (hu : 0 ≤ u) (huz : u ≤ nvTarget μ h p)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
      (fun k => (pertPolicy S (nvTarget μ h p) u).y k ω) t) ∂S.P ≤
    ENNReal.ofReal (n * mismatch μ h p (nvTarget μ h p) +
      (1 + (n - 1) * (μ (Set.Ici (nvTarget μ h p))).toReal) *
        (mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p)) +
      w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P -
      w * (μ (Set.Ici (nvTarget μ h p))).toReal *
        ∑ k ∈ Finset.range (n - 1), ak μ m (nvTarget μ h p) (fmin u) k) := by
  obtain ⟨hz0, -, -⟩ := nvTarget_spec μ hμ hh hp
  have hB0 : 0 ≤ mismatch μ h p (nvTarget μ h p) := nvCost_nonneg μ hh.le hp.le
  have hDu : 0 ≤ mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p) := by
    have := nvCost_le_mismatch μ hμ hint hh hp (nvTarget μ h p - u)
    unfold nvCost at this
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = nvTarget μ h p := ⟨_, rfl⟩
  rw [← hz] at hz0 hB0 hDu huz ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = (μ (Set.Ici z)).toReal := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := by rw [hq]; exact ENNReal.toReal_nonneg
  have hqe : μ (Set.Ici z) = ENNReal.ofReal q := by
    rw [hq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  obtain ⟨Du, hDu'⟩ : ∃ Du, Du = mismatch μ h p (z - u) - mismatch μ h p z := ⟨_, rfl⟩
  rw [← hDu'] at hDu ⊢
  -- notation
  have hY : ∀ t, Measurable (fun ω => stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) :=
    fun t => (meas_stock S (pertPolicy S z u) m t).mono (S.𝓕.le t) le_rfl
  have hGm : ∀ t, Measurable (fun ω => gain m n (fun k => S.D k ω) z t) := fun t =>
    gain_meas_env S m n hm z t _ fun j => demand_meas S (t + j)
  have hPm : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) :=
    pack_meas hm (fun k ω => S.D k ω) (fun k => demand_meas S k) z n
  have hPint : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) S.P :=
    pack_integrable hm (fun k ω => S.D k ω) (fun k => demand_meas S k)
      (fun k => demand_integrable hint S k) z n
  have hPnn : ∀ ω, 0 ≤ packing m n (fun k => S.D k ω) (fun _ => z) := fun ω =>
    pack_nonneg hm _ z n
  have hlossm : ∀ t, Measurable (fun ω => lossAt h p (stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω)) := fun t =>
    (lossAt_meas2 h p).comp ((hY t).prodMk (demand_meas S t))
  have hlossnn : ∀ t ω, 0 ≤ lossAt h p (stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω) :=
    fun t ω => lossAt_nonneg hh.le hp.le _ _
  have hsfm : ∀ t, Measurable (fun ω => sigd z (fun k => S.D k ω) t *
      fmin u (gain m n (fun k => S.D k ω) z t)) := fun t =>
    (sig_meas S z t).mul ((fmin_meas u).comp (hGm t))
  have hsig0 : ∀ t ω, 0 ≤ sigd z (fun k => S.D k ω) t := fun t ω => by
    rcases sigd_01 z (fun k => S.D k ω) t with h | h <;> rw [h] <;> norm_num
  have hsfnn : ∀ t ω, 0 ≤ sigd z (fun k => S.D k ω) t *
      fmin u (gain m n (fun k => S.D k ω) z t) := fun t ω =>
    mul_nonneg (hsig0 t ω) (le_min hu (le_max_left _ _))
  -- pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, (∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) +
      w * ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
        fmin u (gain m n (fun k => S.D k ω) z a) ≤
      (∑ t ∈ Finset.range n, lossAt h p (stockAfterOrder m (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω)) +
      w * packing m n (fun k => S.D k ω) (fun _ => z) := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    have hyn : ∀ t, 0 ≤ (pertPolicy S z u).y t ω := fun t => by
      show 0 ≤ z - u * sigd z (fun k => S.D k ω) t
      rcases sigd_01 z (fun k => S.D k ω) t with h | h <;> rw [h] <;> linarith
    have hfifo := fifo_expiry_eq_packing m hm (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) hω hyn n
    have hpp := pack_pert_le m n hm (fun k => S.D k ω) hω z u hu
      (sigd z (fun k => S.D k ω)) (sigd_01 z _) (sigd_clear z _)
    have hgs := gain_sum m n hm (fun k => S.D k ω) z
    have hmin : ∀ a, min u (gain m n (fun k => S.D k ω) z a) =
        fmin u (gain m n (fun k => S.D k ω) z a) := fun a => by
      unfold fmin
      rw [max_eq_right (gain_nonneg m n hm _ z a)]
    simp_rw [hmin] at hpp
    rw [Finset.sum_sub_distrib, hgs] at hpp
    have e1 : ∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t =
        ∑ t ∈ Finset.range n, lossAt h p (stockAfterOrder m (fun k => S.D k ω)
          (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω) +
        w * ∑ t ∈ Finset.range n, expiry m (fun k => S.D k ω)
          (fun k => (pertPolicy S z u).y k ω) t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    have hpp' : packing m n (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) ≤
        packing m n (fun k => S.D k ω) (fun _ => z) -
          ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
            fmin u (gain m n (fun k => S.D k ω) z a) := hpp
    rw [e1, hfifo]
    have := mul_le_mul_of_nonneg_left hpp' hw
    linarith
  have hint1 := lintegral_mono_ae (hpath.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
  -- split the left side
  have hcnn : ∀ t ω, 0 ≤ periodCost m h p w (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t :=
    fun t ω => add_nonneg (hlossnn t ω) (mul_nonneg hw (expiry_nonneg m _ _ t))
  have hL : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) +
      w * ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
        fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P =
      (∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) ∂S.P) +
      ENNReal.ofReal w * ∑ a ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal
        (sigd z (fun k => S.D k ω) a * fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, periodCost m h p w
        (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t) +
        w * ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
          fmin u (gain m n (fun k => S.D k ω) z a)) =
        (∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => (pertPolicy S z u).y k ω) t)) +
        ENNReal.ofReal w * ∑ a ∈ Finset.range n, ENNReal.ofReal
          (sigd z (fun k => S.D k ω) a * fmin u (gain m n (fun k => S.D k ω) z a)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hcnn t ω)
        (mul_nonneg hw (Finset.sum_nonneg fun a _ => hsfnn a ω)),
        ENNReal.ofReal_sum_of_nonneg fun t _ => hcnn t ω, ENNReal.ofReal_mul hw,
        ENNReal.ofReal_sum_of_nonneg fun a _ => hsfnn a ω]
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ =>
        cost_meas_env S (pertPolicy S z u) m h p w t),
      lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => (hsfm a).ennreal_ofReal),
      lintegral_finsetSum _ fun a _ => (hsfm a).ennreal_ofReal]
  -- split the right side
  have hR : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) + w * packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P =
      ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) ∂S.P +
      ENNReal.ofReal w * ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z))
        ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) + w * packing m n (fun k => S.D k ω) (fun _ => z)) =
        (∑ t ∈ Finset.range n, ENNReal.ofReal (lossAt h p
          (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
            (S.D t ω))) +
        ENNReal.ofReal w * ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hlossnn t ω)
        (mul_nonneg hw (hPnn ω)), ENNReal.ofReal_sum_of_nonneg fun t _ => hlossnn t ω,
        ENNReal.ofReal_mul hw]
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ => (hlossm t).ennreal_ofReal),
      lintegral_finsetSum _ fun t _ => (hlossm t).ennreal_ofReal,
      lintegral_const_mul _ hPm.ennreal_ofReal]
  rw [hL, hR] at hint1
  -- the mismatch terms
  have hloss : ∀ t, ∫⁻ ω, ENNReal.ofReal (lossAt h p (stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω)) ∂S.P =
      ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal Du *
        ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) t) ∂S.P := by
    intro t
    have hind : IndepFun (fun ω => stockAfterOrder m (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) (S.D t) S.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (S.indep t).symm (meas_stock S _ m t).comap_le
    have h1 := lintegral_indep (hY t) (demand_meas S t) hind _
      (lossAt_meas2 h p).ennreal_ofReal
    rw [S.law t] at h1
    rw [h1, ← lintegral_const_mul _ (sig_meas S z t).ennreal_ofReal]
    have hc : ENNReal.ofReal (mismatch μ h p z) =
        ∫⁻ _ω, ENNReal.ofReal (mismatch μ h p z) ∂S.P := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hc, ← lintegral_add_left measurable_const]
    apply lintegral_congr_ae
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    rw [mismatch_lintegral μ hint hh.le hp.le]
    have hst : stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t =
        z - u * sigd z (fun k => S.D k ω) t :=
      pert_stock m hm (fun k => S.D k ω) hω z u hu huz t
    rw [hst]
    rcases sigd_01 z (fun k => S.D k ω) t with hs | hs <;> rw [hs]
    · simp
    · rw [mul_one, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add hB0 hDu, hDu']
      congr 1
      ring
  have hsig_sum : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) t)
      ∂S.P = ENNReal.ofReal (1 + (n - 1) * q) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h0 : ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) 0) ∂S.P = 1 := by
      show ∫⁻ _ω, ENNReal.ofReal 1 ∂S.P = 1
      simp
    have hrest : ∀ t ∈ Finset.range n', ∫⁻ ω, ENNReal.ofReal
        (sigd z (fun k => S.D k ω) (t + 1)) ∂S.P = ENNReal.ofReal q := fun t _ => by
      rw [lint_sig S z (t + 1) (by omega), hqe]
    rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [show (n' : ℝ) + 1 - 1 = n' by ring, ENNReal.ofReal_add (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) hq0), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    ring
  -- the expiry savings
  have hsf : ∀ a ∈ Finset.Ico 1 n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) a *
      fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P =
      ENNReal.ofReal (q * ak μ m z (fmin u) (n - 1 - a)) := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hind : IndepFun (fun ω => ind z (S.D a' ω))
        (fun ω => gain m n (fun k => S.D k ω) z (a' + 1)) S.P :=
      indep_future_env S (a' + 1) (S.D a') (S.meas a') (f := ind z) (measurable_ind z)
        (fun M hM => gain_meas_env S m n hm z (a' + 1) M hM)
    have hind2 : IndepFun (fun ω => ENNReal.ofReal (ind z (S.D a' ω)))
        (fun ω => ENNReal.ofReal (fmin u (gain m n (fun k => S.D k ω) z (a' + 1)))) S.P :=
      hind.comp ENNReal.measurable_ofReal (ENNReal.measurable_ofReal.comp (fmin_meas u))
    have hm1 : Measurable (fun ω => ENNReal.ofReal (ind z (S.D a' ω))) :=
      ((measurable_ind z).comp (demand_meas S a')).ennreal_ofReal
    have hm2 : Measurable (fun ω => ENNReal.ofReal
        (fmin u (gain m n (fun k => S.D k ω) z (a' + 1)))) :=
      ((fmin_meas u).comp (hGm (a' + 1))).ennreal_ofReal
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind2
    simp only [Pi.mul_apply] at hmul
    have e : ∀ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) (a' + 1) *
        fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) =
        ENNReal.ofReal (ind z (S.D a' ω)) *
          ENNReal.ofReal (fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) := fun ω =>
      ENNReal.ofReal_mul (hsig0 (a' + 1) ω)
    simp_rw [e]
    rw [hmul]
    have h1 : ∫⁻ ω, ENNReal.ofReal (ind z (S.D a' ω)) ∂S.P = ENNReal.ofReal q := by
      rw [← hqe]
      exact lint_sig S z (a' + 1) (by omega)
    have hfi : Integrable (fun ω => fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) S.P :=
      int_bdd ((fmin_meas u).comp (hGm (a' + 1))) u (fun _ => le_min hu (le_max_left _ _))
        (fun _ => min_le_left _ _)
    have h2 : ∫⁻ ω, ENNReal.ofReal (fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) ∂S.P =
        ENNReal.ofReal (ak μ m z (fmin u) (n - 1 - (a' + 1))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfi
        (ae_of_all _ fun _ => le_min hu (le_max_left _ _)),
        integral_gain S m hm z (fmin u) (fmin_meas u) n (a' + 1) (by omega)]
    rw [h1, h2, ← ENNReal.ofReal_mul hq0]
  have hak0 : ∀ k, 0 ≤ ak μ m z (fmin u) k := fun k =>
    ak_nonneg μ m z (fmin u) (fun x => le_min hu (le_max_left _ _)) k
  have hsum3 : ENNReal.ofReal (q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k) ≤
      ∑ a ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) a *
        fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P := by
    calc ENNReal.ofReal (q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k)
        = ∑ a ∈ Finset.Ico 1 n, ENNReal.ofReal (q * ak μ m z (fmin u) (n - 1 - a)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg hq0 (hak0 k),
            Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          congr 3
          omega
      _ = ∑ a ∈ Finset.Ico 1 n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) a *
            fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P :=
          (Finset.sum_congr rfl hsf).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => Finset.mem_range.2 (Finset.mem_Ico.1 ha).2) (fun _ _ _ => zero_le)
  -- combine
  have hIP : ENNReal.ofReal (∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) =
      ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P :=
    ofReal_integral_eq_lintegral_ofReal hPint (ae_of_all _ hPnn)
  have hPI0 : 0 ≤ ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P := integral_nonneg hPnn
  have hX0 : 0 ≤ w * q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k :=
    mul_nonneg (mul_nonneg hw hq0) (Finset.sum_nonneg fun k _ => hak0 k)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcoef : 0 ≤ 1 + ((n : ℝ) - 1) * q := by nlinarith
  have hRHS : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) ∂S.P +
      ENNReal.ofReal w * ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z))
        ∂S.P = ENNReal.ofReal (n * mismatch μ h p z + (1 + (n - 1) * q) * Du +
          w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) := by
    simp_rw [hloss]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, hsig_sum, ← hIP]
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hB0)
        (mul_nonneg hcoef hDu)) (mul_nonneg hw hPI0),
      ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hB0) (mul_nonneg hcoef hDu),
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hcoef,
      ENNReal.ofReal_mul hw]
    ring
  have hLHS : (∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
      (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t) ∂S.P) +
      ENNReal.ofReal (w * q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k) ≤
      ENNReal.ofReal (n * mismatch μ h p z + (1 + (n - 1) * q) * Du +
          w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) := by
    rw [← hRHS]
    refine le_trans ?_ hint1
    gcongr
    rw [mul_assoc, ENNReal.ofReal_mul hw]
    gcongr
  rw [ENNReal.ofReal_sub _ hX0]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hLHS

lemma limsup_le_of_upper (A : ℕ → ℝ≥0∞) (c : ℕ → ℝ) (c0 : ℝ)
    (hc : Tendsto c atTop (nhds c0))
    (h : ∀ n : ℕ, 1 ≤ n → A n ≤ ENNReal.ofReal (n * c n)) :
    limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop ≤ ENNReal.ofReal c0 := by
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞)⁻¹ * A n ≤ ENNReal.ofReal (c n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    calc (n : ℝ≥0∞)⁻¹ * A n ≤ (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * c n) := by
          gcongr
          exact h n hn
      _ = ENNReal.ofReal (c n) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ← mul_assoc,
            ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  calc limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop
      ≤ limsup (fun n : ℕ => ENNReal.ofReal (c n)) atTop := limsup_le_limsup h2
    _ = ENNReal.ofReal c0 := (ENNReal.tendsto_ofReal hc).limsup_eq

/-- A positive random variable is at least some fixed size with probability close to that
of being positive. -/
lemma exists_u0 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Ω → ℝ) (hF : Measurable F) (ε : ℝ) (hε : 0 < ε) :
    ∃ u0 : ℝ, 0 < u0 ∧ (ν {c | 0 < F c}).toReal - ε < (ν {c | u0 ≤ F c}).toReal := by
  have hmono : Monotone (fun j : ℕ => {c : Ω | 1 / ((j : ℝ) + 1) ≤ F c}) := by
    intro i j hij c hc
    simp only [Set.mem_setOf_eq] at hc ⊢
    refine le_trans ?_ hc
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have hunion : (⋃ j : ℕ, {c : Ω | 1 / ((j : ℝ) + 1) ≤ F c}) = {c | 0 < F c} := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, hj⟩
      exact lt_of_lt_of_le (by positivity) hj
    · intro hc
      obtain ⟨j, hj⟩ := exists_nat_gt (1 / F c)
      refine ⟨j, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hc] at hj
      nlinarith
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hunion] at hlim
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hlim
  obtain ⟨j, hj⟩ := (hlim'.eventually (lt_mem_nhds (show (ν {c | 0 < F c}).toReal - ε <
    (ν {c | 0 < F c}).toReal by linarith))).exists
  exact ⟨1 / ((j : ℝ) + 1), by positivity, hj⟩

/-- `P(D ≤ z - u)` approaches `P(D < z)` as `u` decreases to zero. -/
lemma exists_u1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (z ε : ℝ) (hε : 0 < ε) :
    ∃ u1 : ℝ, 0 < u1 ∧ (μ (Set.Iio z)).toReal - ε < (μ (Set.Iic (z - u1))).toReal := by
  have hmono : Monotone (fun j : ℕ => Set.Iic (z - 1 / ((j : ℝ) + 1))) := by
    intro i j hij
    apply Set.Iic_subset_Iic.2
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
    linarith
  have hunion : (⋃ j : ℕ, Set.Iic (z - 1 / ((j : ℝ) + 1))) = Set.Iio z := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨j, hj⟩
      have : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨j, hj⟩ := exists_nat_gt (1 / (z - x))
      refine ⟨j, ?_⟩
      have hzx : 0 < z - x := by linarith
      rw [div_lt_iff₀ hzx] at hj
      have : 1 / ((j : ℝ) + 1) ≤ z - x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion] at hlim
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim
  obtain ⟨j, hj⟩ := (hlim'.eventually (lt_mem_nhds (show (μ (Set.Iio z)).toReal - ε <
    (μ (Set.Iio z)).toReal by linarith))).exists
  exact ⟨1 / ((j : ℝ) + 1), by positivity, hj⟩

lemma ak_fmin_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (z u u0 : ℝ)
    (hu : 0 < u) (huu0 : u ≤ u0) (k : ℕ) :
    u * ((Measure.infinitePi fun _ : ℕ => μ) {c | u0 ≤ fg m c z k}).toReal ≤
      ak μ m z (fmin u) k := by
  have hfgm : Measurable (fun c : ℕ → ℝ => fg m c z k) := fg_meas m hm z k
  have hAm : MeasurableSet {c : ℕ → ℝ | u0 ≤ fg m c z k} :=
    measurableSet_le measurable_const hfgm
  unfold ak
  rw [← smul_eq_mul, ← Measure.real, ← integral_indicator_one hAm, ← integral_smul]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hAm |>.smul u) ?_ ?_
  · exact int_bdd ((fmin_meas u).comp hfgm) u (fun _ => le_min hu.le (le_max_left _ _))
      (fun _ => min_le_left _ _)
  · intro c
    dsimp only
    by_cases hc : c ∈ {c : ℕ → ℝ | u0 ≤ fg m c z k}
    · rw [Set.indicator_of_mem hc, Pi.one_apply, smul_eq_mul, mul_one]
      simp only [Set.mem_setOf_eq] at hc
      unfold fmin
      rw [min_eq_left]
      exact le_max_of_le_right (le_trans huu0 hc)
    · rw [Set.indicator_of_notMem hc, smul_zero]
      exact le_min hu.le (le_max_left _ _)

lemma left_slope (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) {h p : ℝ}
    (hh : 0 < h) (hp : 0 < p) (z u : ℝ) :
    mismatch μ h p (z - u) - mismatch μ h p z ≤
      u * (p - (p + h) * (μ (Set.Iic (z - u))).toReal) := by
  have h1 := mismatch_sub_ge μ hint hh.le hp.le z (z - u) (Set.Iic (z - u))
    measurableSet_Iic (fun x => sub_ge_Iic hh.le hp.le z (z - u) x)
  rw [Measure.real, show z - (z - u) = u by ring] at h1
  have e : u * ((h + p) * (μ (Set.Iic (z - u))).toReal - p) =
      -(u * (p - (p + h) * (μ (Set.Iic (z - u))).toReal)) := by ring
  rw [e] at h1
  linarith

/-- Necessity: when `w b(z)` exceeds the net marginal saving, lowering the target on the first
day of each clearing cycle by a small `u` makes the expiry saving exceed the mismatch increase. -/
lemma nec_gap {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (z : ℝ) (hz : 0 < z) (S : DemandEnv μ) (L r : ℝ)
    (hr : r = (μ (Set.Iio z)).toReal) (hr1 : r < 1)
    (hbd : ∀ k, |ak μ m z ipos k - L| ≤ 1 * r ^ k / (1 - r))
    (hrate0 : 0 ≤ p - (p + h) * r) (hrate : p - (p + h) * r < w * L) :
    ∃ u φ : ℝ, 0 < u ∧ u ≤ z ∧ Tendsto (ak μ m z (fmin u)) atTop (nhds φ) ∧
      (∀ k, |ak μ m z (fmin u) k - φ| ≤ u * r ^ k / (1 - r)) ∧
      mismatch μ h p (z - u) - mismatch μ h p z - w * φ < 0 := by
  have hr0 : 0 ≤ r := by rw [hr]; exact ENNReal.toReal_nonneg
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = w * L - (p - (p + h) * r) := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hw0 : 0 < w := by
    rcases hw.lt_or_eq with hw' | hw'
    · exact hw'
    · exfalso
      rw [← hw', zero_mul] at hrate
      linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Δ / (3 * w) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hwδ : w * δ = Δ / 3 := by rw [hδ]; field_simp
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, r ^ k0 < δ * (1 - r) / 3 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).eventually
      (gt_mem_nhds (by positivity))).exists
  have hk0' : r ^ k0 / (1 - r) < δ / 3 := by
    rw [div_lt_iff₀ h1r]
    linarith
  have hL2 := (abs_le.1 (hbd k0)).1
  rw [one_mul] at hL2
  -- positive expiry of a fixed size
  obtain ⟨u0, hu00, hu0⟩ := exists_u0 (Measure.infinitePi fun _ : ℕ => μ)
    (fun c => fg m c z k0) (fg_meas m hm z k0) (δ / 3) (by positivity)
  have hposν : ((Measure.infinitePi fun _ : ℕ => μ) {c | 0 < fg m c z k0}).toReal =
      ak μ m z ipos k0 := by
    rw [prob_pos (fun c => fg m c z k0) (fg_meas m hm z k0),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => ipos_nonneg _)]
    rfl
  rw [hposν] at hu0
  -- the left slope of the mismatch cost
  have hph : 0 < p + h := by linarith
  obtain ⟨u1, hu10, hu1⟩ := exists_u1 μ z (Δ / (3 * (p + h))) (by positivity)
  rw [← hr] at hu1
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = min (min u0 u1) z := ⟨_, rfl⟩
  have hu0' : 0 < u := by rw [hu]; exact lt_min (lt_min hu00 hu10) hz
  have huz : u ≤ z := by rw [hu]; exact min_le_right _ _
  have hu_u0 : u ≤ u0 := by rw [hu]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hu_u1 : u ≤ u1 := by rw [hu]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hDu : mismatch μ h p (z - u) - mismatch μ h p z ≤ u * (p - (p + h) * r) + u * (Δ / 3) := by
    have h1 := left_slope μ hint hh hp z u
    have h2 : (μ (Set.Iic (z - u1))).toReal ≤ (μ (Set.Iic (z - u))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.2 (by linarith)))
    have h3 : (p + h) * (r - Δ / (3 * (p + h))) ≤ (p + h) * (μ (Set.Iic (z - u))).toReal := by
      gcongr
      linarith
    have h4 : (p + h) * (r - Δ / (3 * (p + h))) = (p + h) * r - Δ / 3 := by field_simp
    rw [h4] at h3
    have h5 : u * (p - (p + h) * (μ (Set.Iic (z - u))).toReal) ≤
        u * (p - (p + h) * r) + u * (Δ / 3) := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hu0'.le
      linarith
    linarith
  -- the expiry saving
  have hr1' : (μ (Set.Iio z)).toReal < 1 := by rw [← hr]; exact hr1
  obtain ⟨φ, hφlim, hφbd⟩ := ak_lim hμ S m hm z (fmin u) (fmin_meas u) u
    (fun x => le_min hu0'.le (le_max_left _ _)) (fun x => min_le_left _ _) hr1'
  rw [← hr] at hφbd
  refine ⟨u, φ, hu0', huz, hφlim, hφbd, ?_⟩
  have hak := ak_fmin_ge μ m hm z u u0 hu0' hu_u0 k0
  have hφ2 := (abs_le.1 (hφbd k0)).2
  have e1 : u * r ^ k0 / (1 - r) ≤ u * (δ / 3) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hk0'.le hu0'.le
  have e2 : u * (ak μ m z ipos k0 - δ / 3) ≤
      u * ((Measure.infinitePi fun _ : ℕ => μ) {c | u0 ≤ fg m c z k0}).toReal :=
    mul_le_mul_of_nonneg_left hu0.le hu0'.le
  have e3 : u * (L - δ / 3) ≤ u * ak μ m z ipos k0 := by
    apply mul_le_mul_of_nonneg_left _ hu0'.le
    linarith
  -- φ ≥ u (L - δ)
  have hφlow : u * L - u * δ ≤ φ := by
    have f1 : u * (ak μ m z ipos k0 - δ / 3) = u * ak μ m z ipos k0 - u * (δ / 3) := by ring
    have f2 : u * (L - δ / 3) = u * L - u * (δ / 3) := by ring
    have f3 : u * δ = 3 * (u * (δ / 3)) := by ring
    linarith
  have hwφ : w * (u * L - u * δ) ≤ w * φ := mul_le_mul_of_nonneg_left hφlow hw
  have f4 : w * (u * L - u * δ) = u * (w * L) - u * (w * δ) := by ring
  have f5 : u * (w * δ) = u * (Δ / 3) := by rw [hwδ]
  have f6 : u * Δ = u * (w * L) - u * (p - (p + h) * r) := by rw [hΔ]; ring
  have f7 : 0 < u * Δ := mul_pos hu0' hΔ0
  have f8 : u * (Δ / 3) = u * Δ / 3 := by ring
  linarith

lemma ak_le_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (s : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (k : ℕ) :
    ak μ m s f k ≤ B := by
  unfold ak
  calc ∫ c, f (fg m c s k) ∂(Measure.infinitePi fun _ : ℕ => μ)
      ≤ ∫ _c, B ∂(Measure.infinitePi fun _ : ℕ => μ) :=
        integral_mono (int_bdd (hf.comp (fg_meas m hm s k)) B (fun _ => hf0 _) (fun _ => hfB _))
          (integrable_const B) (fun _ => hfB _)
    _ = B := by simp

/-- The perturbed policy costs strictly less than the newsvendor target in the long run. -/
lemma nec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (u φ r : ℝ) (hu : 0 < u) (huz : u ≤ nvTarget μ h p)
    (hr : r = (μ (Set.Iio (nvTarget μ h p))).toReal) (hr1 : r < 1)
    (hφbd : ∀ k, |ak μ m (nvTarget μ h p) (fmin u) k - φ| ≤ u * r ^ k / (1 - r))
    (hgap : mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p) - w * φ < 0)
    (W : ℝ) (hW : Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω)
      (fun _ => nvTarget μ h p) ∂S.P) / n) atTop (nhds W))
    (hpos : 0 < mismatch μ h p (nvTarget μ h p) + w * W) :
    avgCost S m h p w (pertPolicy S (nvTarget μ h p) u).y <
      ENNReal.ofReal (mismatch μ h p (nvTarget μ h p) + w * W) := by
  have hr0 : 0 ≤ r := by rw [hr]; exact ENNReal.toReal_nonneg
  have hqr : (μ (Set.Ici (nvTarget μ h p))).toReal = 1 - r := by
    rw [hr, ← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hq0 : 0 < 1 - r := by linarith
  have hak0 : ∀ k, 0 ≤ ak μ m (nvTarget μ h p) (fmin u) k := fun k =>
    ak_nonneg μ m _ (fmin u) (fun x => le_min hu.le (le_max_left _ _)) k
  have hakB : ∀ k, ak μ m (nvTarget μ h p) (fmin u) k ≤ u := fun k =>
    ak_le_bound μ m hm _ (fmin u) (fmin_meas u) u (fun x => le_min hu.le (le_max_left _ _))
      (fun x => min_le_left _ _) k
  -- the per-period bound, divided by n
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, c = fun n : ℕ => mismatch μ h p (nvTarget μ h p) +
      ((1 + ((n : ℝ) - 1) * (1 - r)) / n) *
        (mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p)) +
      w * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P) / n) -
      w * (1 - r) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1),
        ak μ m (nvTarget μ h p) (fmin u) k) := ⟨_, rfl⟩
  have hbound : ∀ n : ℕ, 1 ≤ n → ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal
      (periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S (nvTarget μ h p) u).y k ω) t) ∂S.P ≤
      ENNReal.ofReal (n * c n) := by
    intro n hn
    have hb := pert_bound hμ hint m hm hh hp hw S u hu.le huz n hn
    rw [hqr] at hb
    refine hb.trans (le_of_eq ?_)
    congr 1
    rw [hcdef]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  -- limits
  have h1 : Tendsto (fun n : ℕ => (1 + ((n : ℝ) - 1) * (1 - r)) / n) atTop (nhds (1 - r)) := by
    have h := (tendsto_const_nhds (x := 1 - r)).add (tendsto_const_div_atTop_nhds_zero_nat r)
    rw [add_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring
  have h3a : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      ak μ m (nvTarget μ h p) (fmin u) k) atTop (nhds φ) :=
    cesaro_geom _ φ u r hr0 hr1 hu.le hφbd
  have h3b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ak μ m (nvTarget μ h p) (fmin u) (n - 1)) atTop
      (nhds 0) := by
    refine squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (hak0 _))
      (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat u)
    rw [div_eq_mul_inv, mul_comm u]
    exact mul_le_mul_of_nonneg_left (hakB _) (inv_nonneg.2 (Nat.cast_nonneg n))
  have h3 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1),
      ak μ m (nvTarget μ h p) (fmin u) k) atTop (nhds φ) := by
    have h := h3a.sub h3b
    rw [sub_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    ring
  have hc : Tendsto c atTop (nhds (mismatch μ h p (nvTarget μ h p) +
      (1 - r) * (mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p)) +
      w * W - w * (1 - r) * φ)) := by
    rw [hcdef]
    exact ((tendsto_const_nhds.add (h1.mul_const _)).add (hW.const_mul w)).sub
      (h3.const_mul (w * (1 - r)))
  have hlim := limsup_le_of_upper _ c _ hc hbound
  unfold avgCost
  refine lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff hpos).2 ?_)
  nlinarith

lemma g_zero_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) {h p : ℝ}
    (hh : 0 < h) (hp : 0 < p) (z : ℝ) (h0 : mismatch μ h p z = 0) : μ (Set.Iio z) = 0 := by
  unfold mismatch at h0
  have hnn : 0 ≤ᵐ[μ] (fun x => h * max 0 (z - x) + p * max 0 (x - z)) :=
    ae_of_all _ fun x => add_nonneg (mul_nonneg hh.le (le_max_left _ _))
      (mul_nonneg hp.le (le_max_left _ _))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (loss_integrable μ hint hh.le hp.le z)).1 h0
  have hnull := ae_iff.1 hae
  refine measure_mono_null (fun x hx => ?_) hnull
  simp only [Set.mem_Iio] at hx
  simp only [Set.mem_setOf_eq, Pi.zero_apply]
  have h1 : 0 < h * max 0 (z - x) := mul_pos hh (lt_max_of_lt_right (by linarith))
  have h2 : 0 ≤ p * max 0 (x - z) := mul_nonneg hp.le (le_max_left _ _)
  linarith

lemma short_le {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m)
    (z : ℝ) : S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < z} ≤ μ (Set.Iio z) := by
  have hsub : {ω | ∑ j ∈ Finset.range m, S.D j ω < z} ≤ᵐ[S.P] S.D 0 ⁻¹' Set.Iio z := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω hlt
    show S.D 0 ω < z
    have : S.D 0 ω ≤ ∑ j ∈ Finset.range m, S.D j ω :=
      Finset.single_le_sum (f := fun j => S.D j ω) (fun j _ => hω j)
        (Finset.mem_range.2 (by omega))
    exact lt_of_le_of_lt this hlt
  calc S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < z} ≤ S.P (S.D 0 ⁻¹' Set.Iio z) :=
        measure_mono_ae hsub
    _ = μ (Set.Iio z) := by
        rw [← Measure.map_apply (demand_meas S 0) measurableSet_Iio, S.law 0]


/-! ### Clearing cycles -/

/-- Length of the clearing cycle `c 0, c 1, …`: one plus the index of the first value `≥ z`. -/
noncomputable def Ncy (z : ℝ) (c : ℕ → ℝ) : ℕ := sInf {N : ℕ | 1 ≤ N ∧ z ≤ c (N - 1)}

lemma cycleLength_eq (ξ : ℕ → ℝ) (z : ℝ) (pos : ℕ) :
    cycleLength ξ z pos = Ncy z (fun i => ξ (pos + 1 + i)) := by
  unfold cycleLength Ncy
  congr 1
  ext N
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [show pos + 1 + (N - 1) = pos + N by omega]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [show pos + 1 + (N - 1) = pos + N by omega] at h2

lemma lt_Ncy_iff (z : ℝ) (c : ℕ → ℝ) (hex : ∃ k, z ≤ c k) (i : ℕ) :
    i < Ncy z c ↔ ∀ j < i, c j < z := by
  obtain ⟨k, hk⟩ := hex
  have hne : {N : ℕ | 1 ≤ N ∧ z ≤ c (N - 1)}.Nonempty :=
    ⟨k + 1, by omega, by simpa using hk⟩
  have hmem : 1 ≤ Ncy z c ∧ z ≤ c (Ncy z c - 1) := Nat.sInf_mem hne
  have hmin : ∀ N, 1 ≤ N → z ≤ c (N - 1) → Ncy z c ≤ N := fun N h1 h2 =>
    Nat.sInf_le ⟨h1, h2⟩
  constructor
  · intro hi j hj
    by_contra hc
    push_neg at hc
    have := hmin (j + 1) (by omega) (by simpa using hc)
    omega
  · intro h
    by_contra hc
    push_neg at hc
    have := h (Ncy z c - 1) (by omega)
    linarith [hmem.2]

lemma Ncy_pos (z : ℝ) (c : ℕ → ℝ) (hex : ∃ k, z ≤ c k) : 1 ≤ Ncy z c := by
  obtain ⟨k, hk⟩ := hex
  exact (Nat.sInf_mem (s := {N : ℕ | 1 ≤ N ∧ z ≤ c (N - 1)})
    ⟨k + 1, by omega, by simpa using hk⟩).1

lemma Ncy_clear (z : ℝ) (c : ℕ → ℝ) (hex : ∃ k, z ≤ c k) : z ≤ c (Ncy z c - 1) := by
  obtain ⟨k, hk⟩ := hex
  exact (Nat.sInf_mem (s := {N : ℕ | 1 ≤ N ∧ z ≤ c (N - 1)})
    ⟨k + 1, by omega, by simpa using hk⟩).2

/-- Probability that the `k` demands from period `a` on all fall below `z`. -/
lemma noclear_prob' {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (a k : ℕ) :
    S.P {ω | ∀ j < k, S.D (a + j) ω < z} = μ (Set.Iio z) ^ k := by
  have hind : iIndepFun (fun j => S.D (a + j)) S.P :=
    (demand_iIndep S).precomp (g := fun j => a + j) (fun x y hxy => by simpa using hxy)
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) (Finset.range k)
    (sets := fun _ => Set.Iio z) (fun _ _ => measurableSet_Iio)
  have e : {ω | ∀ j < k, S.D (a + j) ω < z} =
      ⋂ j ∈ Finset.range k, S.D (a + j) ⁻¹' Set.Iio z := by
    ext ω
    simp
  have hi : ∀ i, S.P (S.D i ⁻¹' Set.Iio z) = μ (Set.Iio z) := fun i => by
    rw [← Measure.map_apply (demand_meas S i) measurableSet_Iio, S.law i]
  rw [e, h]
  simp [hi]

lemma noclear_meas' {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (a k : ℕ) :
    MeasurableSet {ω | ∀ j < k, S.D (a + j) ω < z} := by
  have e : {ω | ∀ j < k, S.D (a + j) ω < z} =
      ⋂ j ∈ Finset.range k, S.D (a + j) ⁻¹' Set.Iio z := by
    ext ω
    simp
  rw [e]
  exact Finset.measurableSet_biInter _ fun j _ => demand_meas S (a + j) measurableSet_Iio

/-- A clearing demand eventually occurs, almost surely. -/
lemma ae_clear {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (hq : μ (Set.Iio z) < 1) (a : ℕ) :
    ∀ᵐ ω ∂S.P, ∃ k, z ≤ S.D (a + k) ω := by
  rw [ae_iff]
  have hsub : {ω | ¬ ∃ k, z ≤ S.D (a + k) ω} ⊆ ⋂ k : ℕ, {ω | ∀ j < k, S.D (a + j) ω < z} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_exists, not_le] at hω
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact fun k j _ => hω j
  refine measure_mono_null hsub ?_
  have hanti : Antitone (fun k : ℕ => {ω | ∀ j < k, S.D (a + j) ω < z}) := by
    intro i k hik ω hω j hj
    exact hω j (by omega)
  have hlim := tendsto_measure_iInter_atTop (μ := S.P)
    (fun k => (noclear_meas' S z a k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have e : (S.P ∘ fun k : ℕ => {ω | ∀ j < k, S.D (a + j) ω < z}) =
      fun k : ℕ => μ (Set.Iio z) ^ k := by
    funext k
    exact noclear_prob' S z a k
  rw [e] at hlim
  have h0 : Tendsto (fun k : ℕ => μ (Set.Iio z) ^ k) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
  exact tendsto_nhds_unique hlim h0

lemma noclear_meas_F {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (i : ℕ) :
    MeasurableSet[S.𝓕 i] {ω | ∀ j < i, S.D j ω < z} := by
  have e : {ω | ∀ j < i, S.D j ω < z} = ⋂ j ∈ Finset.range i, S.D j ⁻¹' Set.Iio z := by
    ext ω
    simp
  rw [e]
  refine Finset.measurableSet_biInter _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact ((S.meas j).mono (S.𝓕.mono (show j + 1 ≤ i by omega)) le_rfl) measurableSet_Iio

/-- Renewal sum over one clearing cycle of a fresh demand sequence. -/
lemma lint_cycle_sum {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hq : μ (Set.Iio z) < 1) (G : ℕ → ℝ → ℝ≥0∞) (hG : ∀ i, Measurable (G i)) :
    ∫⁻ ω, ∑ i ∈ Finset.range (Ncy z (fun k => S.D k ω)), G i (S.D i ω) ∂S.P =
      ∑' i, (∫⁻ x, G i x ∂μ) * μ (Set.Iio z) ^ i := by
  have hA : ∀ i, MeasurableSet {ω | ∀ j < i, S.D j ω < z} := fun i =>
    S.𝓕.le i _ (noclear_meas_F S z i)
  have hae : ∀ᵐ ω ∂S.P, ∑ i ∈ Finset.range (Ncy z (fun k => S.D k ω)), G i (S.D i ω) =
      ∑' i, Set.indicator {ω | ∀ j < i, S.D j ω < z} (fun ω => G i (S.D i ω)) ω := by
    filter_upwards [ae_clear S z hq 0] with ω hω
    have hex : ∃ k, z ≤ S.D k ω := by simpa using hω
    rw [tsum_eq_sum (s := Finset.range (Ncy z (fun k => S.D k ω)))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range, lt_Ncy_iff z _ hex] at hi
      rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ j < i, S.D j ω < z} from hi)]
    · intro i hi
      rw [Finset.mem_range, lt_Ncy_iff z _ hex] at hi
      exact Set.indicator_of_notMem (show ω ∉ {ω | ∀ j < i, S.D j ω < z} from hi) _
  rw [lintegral_congr_ae hae, lintegral_tsum fun i =>
    ((Measurable.indicator (show Measurable (fun ω => G i (S.D i ω)) from
      (hG i).comp (demand_meas S i)) (hA i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  have hind : IndepFun (S.D i) (Set.indicator {ω | ∀ j < i, S.D j ω < z} (fun _ => (1 : ℝ≥0∞)))
      S.P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (S.indep i) ?_
    exact (measurable_const.indicator (noclear_meas_F S z i)).comap_le
  have hind2 : IndepFun (G i ∘ S.D i)
      (Set.indicator {ω | ∀ j < i, S.D j ω < z} (fun _ => (1 : ℝ≥0∞))) S.P :=
    hind.comp (hG i) measurable_id
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((hG i).comp (demand_meas S i)) (measurable_const.indicator (hA i)) hind2
  have e1 : (fun ω => Set.indicator {ω | ∀ j < i, S.D j ω < z} (fun ω => G i (S.D i ω)) ω) =
      ((G i ∘ S.D i) * Set.indicator {ω | ∀ j < i, S.D j ω < z} (fun _ => (1 : ℝ≥0∞))) := by
    funext ω
    by_cases hω : ω ∈ {ω | ∀ j < i, S.D j ω < z}
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  rw [e1, hmul]
  have e2 : ∫⁻ ω, (G i ∘ S.D i) ω ∂S.P = ∫⁻ x, G i x ∂μ := by
    show ∫⁻ ω, G i (S.D i ω) ∂S.P = _
    rw [← lintegral_map (hG i) (demand_meas S i), S.law i]
  have e3 : ∫⁻ ω, Set.indicator {ω | ∀ j < i, S.D j ω < z} (fun _ => (1 : ℝ≥0∞)) ω ∂S.P =
      μ (Set.Iio z) ^ i := by
    rw [lintegral_indicator_const (hA i), one_mul]
    simpa using noclear_prob' S z 0 i
  rw [e2, e3]

lemma prob_Ici_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (z : ℝ) :
    (1 - μ (Set.Iio z))⁻¹ = (μ (Set.Ici z))⁻¹ := by
  rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio]

/-- Mean cycle length. -/
lemma lint_Ncy {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hq : μ (Set.Iio z) < 1) :
    ∫⁻ ω, (Ncy z (fun k => S.D k ω) : ℝ≥0∞) ∂S.P = (μ (Set.Ici z))⁻¹ := by
  have h := lint_cycle_sum S z hq (fun _ _ => 1) (fun _ => measurable_const)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, lintegral_const,
    measure_univ, one_mul] at h
  rw [h, ENNReal.tsum_geometric, prob_Ici_eq]


/-! ## Part 1: cycle quantities, shift identities, pathwise facts, measurability -/

/-- Cost of a clearing cycle `c 0, …, c (N - 1)`: mismatch on all `N` days plus `w P_{N-1}(s)`. -/
noncomputable def Kcy (m : ℕ) (h p w z s : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Ncy z c), lossAt h p s (c i) + w * packing m (Ncy z c - 1) c (fun _ => s)

/-- The cycle part of the step `H`. -/
noncomputable def Hcy (m : ℕ) (h p w z : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (s : ℝ)
    (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Ncy z c), ((h + p) * (if c i ≤ s then 1 else 0) - p) +
    w * (count c (Ncy z c - 1) s : ℝ)

/-- The step of an iteration whose draws are `c 0` (pilot), `c 1`, …. -/
noncomputable def Hpil (m : ℕ) (h p w z : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (s : ℝ)
    (c : ℕ → ℝ) : ℝ :=
  if c 0 < z then 0 else Hcy m h p w z count s (fun i => c (i + 1))

/-- Number of cycle draws used by an iteration (after its pilot). -/
noncomputable def Npil (z : ℝ) (c : ℕ → ℝ) : ℕ :=
  if c 0 < z then 0 else Ncy z (fun i => c (i + 1))

/-- Indicator that the pilot is at least `z`. -/
noncomputable def Ipil (z : ℝ) (c : ℕ → ℝ) : ℝ := if c 0 < z then 0 else 1

lemma shift_fun_eq (ξ : ℕ → ℝ) (pos : ℕ) :
    (fun i => ξ (i + 1 + pos)) = (fun i => ξ (pos + 1 + i)) :=
  funext fun i => by rw [show i + 1 + pos = pos + 1 + i by omega]

lemma step_shift (m : ℕ) (h p w z : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ) (pos : ℕ)
    (s : ℝ) :
    calibStep m h p w z count ξ pos s = Hpil m h p w z count s (fun k => ξ (k + pos)) := by
  unfold calibStep Hpil
  simp only [Nat.zero_add]
  rw [shift_fun_eq ξ pos]
  unfold Hcy
  rw [cycleLength_eq]

lemma next_shift (ξ : ℕ → ℝ) (z : ℝ) (pos : ℕ) :
    calibNext ξ z pos = pos + 1 + Npil z (fun k => ξ (k + pos)) := by
  unfold calibNext Npil
  simp only [Nat.zero_add]
  rw [shift_fun_eq ξ pos, cycleLength_eq]
  split_ifs <;> simp

lemma card_window_le {m n : ℕ} {J : Finset ℕ} (hJ : J ∈ windowCollections m n) :
    J.card * m ≤ n := by
  have h1 := sum_windows_le m n J hJ (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

lemma count_bound {m : ℕ} (hm : 1 ≤ m) {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s) (c : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    (count c n s : ℝ) ≤ n / m := by
  obtain ⟨J, hJ, -, hc⟩ := hcount c n s
  have := card_window_le hJ
  rw [← hc]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  exact_mod_cast this

lemma Hcy_abs_le {m : ℕ} (hm : 1 ≤ m) {h p w z : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s) (s : ℝ) (c : ℕ → ℝ) :
    |Hcy m h p w z count s c| ≤ (Ncy z c : ℝ) * (max h p + w / m) := by
  unfold Hcy
  have h1 : |∑ i ∈ Finset.range (Ncy z c), ((h + p) * (if c i ≤ s then (1 : ℝ) else 0) - p)| ≤
      (Ncy z c : ℝ) * max h p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ i ∈ Finset.range (Ncy z c),
        |(h + p) * (if c i ≤ s then (1 : ℝ) else 0) - p| ≤ max h p := by
      intro i _
      split_ifs
      · rw [mul_one, add_sub_cancel_right, abs_of_nonneg hh]; exact le_max_left _ _
      · rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg hp]; exact le_max_right _ _
    refine (Finset.sum_le_sum hb).trans ?_
    simp
  have h2 : 0 ≤ w * (count c (Ncy z c - 1) s : ℝ) := mul_nonneg hw (Nat.cast_nonneg _)
  have h3 : w * (count c (Ncy z c - 1) s : ℝ) ≤ w * ((Ncy z c : ℝ) / m) := by
    apply mul_le_mul_of_nonneg_left _ hw
    refine (count_bound hm hcount c _ s).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.sub_le _ _
  calc _ ≤ |∑ i ∈ Finset.range (Ncy z c), ((h + p) * (if c i ≤ s then (1 : ℝ) else 0) - p)| +
        |w * (count c (Ncy z c - 1) s : ℝ)| := abs_add_le _ _
    _ ≤ (Ncy z c : ℝ) * max h p + w * ((Ncy z c : ℝ) / m) := by
        rw [abs_of_nonneg h2]; linarith
    _ = (Ncy z c : ℝ) * (max h p + w / m) := by ring

lemma Kcy_sub_ge {m : ℕ} (hm : 1 ≤ m) {h p w z : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s) (s u : ℝ) (c : ℕ → ℝ) :
    (u - s) * Hcy m h p w z count s c ≤ Kcy m h p w z u c - Kcy m h p w z s c := by
  unfold Hcy Kcy
  obtain ⟨J, hJ, hsum, hcard⟩ := hcount c (Ncy z c - 1) s
  have hP : (count c (Ncy z c - 1) s : ℝ) * (u - s) ≤
      packing m (Ncy z c - 1) c (fun _ => u) - packing m (Ncy z c - 1) c (fun _ => s) := by
    have h1 := le_packing hm c (fun _ => u) hJ
    have e : ∑ i ∈ J, windowSurplus m c (fun _ => u) i =
        ∑ i ∈ J, windowSurplus m c (fun _ => s) i + (J.card : ℝ) * (u - s) := by
      unfold windowSurplus
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hsum, hcard] at h1
    linarith
  have hW : (u - s) * (w * (count c (Ncy z c - 1) s : ℝ)) ≤
      w * packing m (Ncy z c - 1) c (fun _ => u) - w * packing m (Ncy z c - 1) c (fun _ => s) := by
    have := mul_le_mul_of_nonneg_left hP hw
    calc (u - s) * (w * (count c (Ncy z c - 1) s : ℝ))
        = w * ((count c (Ncy z c - 1) s : ℝ) * (u - s)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hL : ∑ i ∈ Finset.range (Ncy z c), (u - s) * ((h + p) * (if c i ≤ s then 1 else 0) - p) ≤
      ∑ i ∈ Finset.range (Ncy z c), lossAt h p u (c i) -
        ∑ i ∈ Finset.range (Ncy z c), lossAt h p s (c i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := sub_ge_Iic hh hp u s (c i)
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply] at this
    unfold lossAt
    exact this
  rw [mul_add, Finset.mul_sum]
  linarith

lemma lossAt_nonneg' {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s x : ℝ) : 0 ≤ lossAt h p s x :=
  lossAt_nonneg hh hp s x

lemma Kcy_nonneg {m : ℕ} (hm : 1 ≤ m) {h p w z : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (s : ℝ) (c : ℕ → ℝ) : 0 ≤ Kcy m h p w z s c :=
  add_nonneg (Finset.sum_nonneg fun i _ => lossAt_nonneg hh hp _ _)
    (mul_nonneg hw (pack_nonneg hm _ _ _))

/-- Pathwise subgradient inequality for one iteration. -/
lemma Hpil_sub_ge {m : ℕ} (hm : 1 ≤ m) {h p w z : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s) (s u : ℝ) (c : ℕ → ℝ) :
    Ipil z c * Kcy m h p w z s (fun i => c (i + 1)) ≤
      Hpil m h p w z count s c * (s - u) + Ipil z c * Kcy m h p w z u (fun i => c (i + 1)) := by
  unfold Ipil Hpil
  split_ifs with h0
  · simp
  · have := Kcy_sub_ge (z := z) hm hh hp hw hcount s u (fun i => c (i + 1))
    have e : Hcy m h p w z count s (fun i => c (i + 1)) * (s - u) =
        -((u - s) * Hcy m h p w z count s (fun i => c (i + 1))) := by ring
    rw [e]
    linarith

lemma Hpil_abs_le {m : ℕ} (hm : 1 ≤ m) {h p w z : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s) (s : ℝ) (c : ℕ → ℝ) :
    |Hpil m h p w z count s c| ≤ (Npil z c : ℝ) * (max h p + w / m) := by
  unfold Hpil Npil
  split_ifs
  · simp
  · exact Hcy_abs_le hm hh hp hw hcount s _

/-! ### Measurability -/

lemma meas_comp_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : ℕ → α → β}
    (hg : ∀ n, Measurable (g n)) {N : α → ℕ} (hN : Measurable N) :
    Measurable (fun x => g (N x) x) := by
  have : Measurable (fun q : α × ℕ => g q.2 q.1) :=
    measurable_from_prod_countable_left fun n => hg n
  exact this.comp (measurable_id.prodMk hN)

lemma Ncy_eq_zero_iff (z : ℝ) (c : ℕ → ℝ) : Ncy z c = 0 ↔ ∀ k, c k < z := by
  constructor
  · intro h k
    by_contra hk
    push_neg at hk
    have := Ncy_pos z c ⟨k, hk⟩
    omega
  · intro hno
    unfold Ncy
    rw [Nat.sInf_eq_zero]
    right
    ext N
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    exact hno _

lemma Ncy_eq_iff (z : ℝ) (c : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Ncy z c = n ↔ z ≤ c (n - 1) ∧ ∀ j < n - 1, c j < z := by
  constructor
  · intro h
    have hex : ∃ k, z ≤ c k := by
      by_contra hno
      push_neg at hno
      have := (Ncy_eq_zero_iff z c).2 hno
      omega
    refine ⟨h ▸ Ncy_clear z c hex, fun j hj => ?_⟩
    exact (lt_Ncy_iff z c hex (n - 1)).1 (by omega) j hj
  · rintro ⟨h1, h2⟩
    have hex : ∃ k, z ≤ c k := ⟨_, h1⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨hn, h1⟩
    · have := (lt_Ncy_iff z c hex (n - 1)).2 h2
      omega

lemma Ncy_meas (z : ℝ) : Measurable (fun c : ℕ → ℝ => Ncy z c) := by
  apply measurable_to_countable'
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun c : ℕ → ℝ => Ncy z c) ⁻¹' {0} = ⋂ k, {c : ℕ → ℝ | c k < z} := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact Ncy_eq_zero_iff z c
    rw [e]
    exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_pi_apply k) measurable_const
  · have e : (fun c : ℕ → ℝ => Ncy z c) ⁻¹' {n} =
        {c : ℕ → ℝ | z ≤ c (n - 1)} ∩ ⋂ j ∈ Finset.range (n - 1), {c : ℕ → ℝ | c j < z} := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_iInter, Finset.mem_range]
      exact Ncy_eq_iff z c n hn
    rw [e]
    exact (measurableSet_le measurable_const (measurable_pi_apply _)).inter
      (Finset.measurableSet_biInter _ fun j _ =>
        measurableSet_lt (measurable_pi_apply j) measurable_const)

lemma shift1_meas : Measurable (fun c : ℕ → ℝ => fun i => c (i + 1)) :=
  measurable_pi_lambda (fun c : ℕ → ℝ => fun i => c (i + 1)) fun i => measurable_pi_apply (i + 1)

lemma Hcy_meas {m : ℕ} {h p w z : ℝ} {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ))) :
    Measurable (fun x : ℝ × (ℕ → ℝ) => Hcy m h p w z count x.1 x.2) := by
  unfold Hcy
  have hN : Measurable (fun x : ℝ × (ℕ → ℝ) => Ncy z x.2) := (Ncy_meas z).comp measurable_snd
  refine Measurable.add ?_ ?_
  · refine meas_comp_nat (g := fun n (x : ℝ × (ℕ → ℝ)) =>
      ∑ i ∈ Finset.range n, ((h + p) * (if x.2 i ≤ x.1 then (1 : ℝ) else 0) - p))
      (fun n => Finset.measurable_sum _ fun i _ => ?_) hN
    have hci : Measurable (fun x : ℝ × (ℕ → ℝ) => x.2 i) := by fun_prop
    exact (measurable_const.mul (Measurable.ite
      (measurableSet_le hci measurable_fst)
      measurable_const measurable_const)).sub measurable_const
  · exact measurable_const.mul (meas_comp_nat
      (g := fun n (x : ℝ × (ℕ → ℝ)) => (count x.2 (n - 1) x.1 : ℝ))
      (fun n => (hmeas (n - 1)).comp measurable_swap) hN)

lemma Kcy_meas {m : ℕ} (hm : 1 ≤ m) (h p w z s : ℝ) :
    Measurable (fun c : ℕ → ℝ => Kcy m h p w z s c) := by
  unfold Kcy
  refine Measurable.add ?_ ?_
  · exact meas_comp_nat (g := fun n (c : ℕ → ℝ) => ∑ i ∈ Finset.range n, lossAt h p s (c i))
      (fun n => Finset.measurable_sum _ fun i _ =>
        (lossAt_meas2 h p).comp (measurable_const.prodMk (measurable_pi_apply i))) (Ncy_meas z)
  · exact measurable_const.mul (meas_comp_nat
      (g := fun n (c : ℕ → ℝ) => packing m (n - 1) c (fun _ => s))
      (fun n => pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply k) s (n - 1))
      (Ncy_meas z))

lemma Hpil_meas {m : ℕ} {h p w z : ℝ} {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ))) :
    Measurable (fun x : ℝ × (ℕ → ℝ) => Hpil m h p w z count x.1 x.2) := by
  have h1 : Measurable (fun x : ℝ × (ℕ → ℝ) => (x.1, fun i => x.2 (i + 1))) := by fun_prop
  have h2 := (Hcy_meas (m := m) (h := h) (p := p) (w := w) (z := z) hmeas).comp h1
  have h3 : MeasurableSet {x : ℝ × (ℕ → ℝ) | x.2 0 < z} :=
    measurableSet_lt (by fun_prop) measurable_const
  have e : (fun x : ℝ × (ℕ → ℝ) => Hpil m h p w z count x.1 x.2) = fun x =>
      if x.2 0 < z then 0 else Hcy m h p w z count x.1 (fun i => x.2 (i + 1)) := rfl
  rw [e]
  exact Measurable.ite h3 measurable_const h2

lemma Npil_meas (z : ℝ) : Measurable (fun c : ℕ → ℝ => Npil z c) := by
  unfold Npil
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
    measurable_const ((Ncy_meas z).comp shift1_meas)

lemma Ipil_meas (z : ℝ) : Measurable (fun c : ℕ → ℝ => Ipil z c) := by
  unfold Ipil
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
    measurable_const measurable_const

/-! ## Part 2: expectations over one iteration (on the canonical draw space) -/

set_option hygiene false in
local notation "νμ" => Measure.infinitePi (fun _ : ℕ => μ)

lemma lint_path {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k : ℕ)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (fun t => S.D (t + k) ω) ∂S.P = ∫⁻ c, F c ∂νμ := by
  rw [← demand_law_shift S k, lintegral_map hF
    (measurable_pi_lambda _ fun t => demand_meas S (t + k))]

lemma lint_path0 {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (fun t => S.D t ω) ∂S.P = ∫⁻ c, F c ∂νμ := by
  simpa using lint_path S 0 F hF

lemma law_path0 {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) :
    S.P.map (fun ω (t : ℕ) => S.D t ω) = νμ := by
  simpa using demand_law_shift S 0

/-- Independence of a demand and the demands after it. -/
lemma lint_pilot {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (j : ℕ)
    (G : ℝ → ℝ≥0∞) (hG : Measurable G) (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, G (S.D j ω) * F (fun t => S.D (t + (j + 1)) ω) ∂S.P =
      (∫⁻ x, G x ∂μ) * ∫⁻ c, F c ∂νμ := by
  have hX : Measurable (fun ω (t : ℕ) => S.D (t + (j + 1)) ω) :=
    measurable_pi_lambda _ fun t => demand_meas S _
  have hind := indep_future_env S (j + 1) (S.D j) (S.meas j) (f := id) measurable_id
    (G := fun ω (t : ℕ) => S.D (t + (j + 1)) ω) (fun M hM => measurable_pi_lambda _ fun t => by
      rw [show t + (j + 1) = j + 1 + t by omega]; exact hM t)
  have h3 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (f := fun ω => G (S.D j ω)) (g := fun ω => F (fun t => S.D (t + (j + 1)) ω))
    (hG.comp (demand_meas S j)).aemeasurable (hF.comp hX).aemeasurable (hind.comp hG hF)
  rw [h3, lint_path S (j + 1) F hF, ← lintegral_map hG (demand_meas S j), S.law j]

lemma lint_pil {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)
    (G : ℝ → ℝ≥0∞) (hG : Measurable G) (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ c, G (c 0) * F (fun t => c (t + 1)) ∂νμ = (∫⁻ x, G x ∂μ) * ∫⁻ c, F c ∂νμ := by
  have hm : Measurable (fun c : ℕ → ℝ => G (c 0) * F (fun t => c (t + 1))) :=
    (hG.comp (measurable_pi_apply 0)).mul (hF.comp shift1_meas)
  rw [← lint_path0 S _ hm]
  simpa using lint_pilot S 0 G hG F hF

lemma lint_Ici (μ : Measure ℝ) (z : ℝ) :
    ∫⁻ x, (if z ≤ x then (1 : ℝ≥0∞) else 0) ∂μ = μ (Set.Ici z) := by
  have e : (fun x : ℝ => if z ≤ x then (1 : ℝ≥0∞) else 0) = (Set.Ici z).indicator 1 := by
    funext x
    simp [Set.indicator_apply]
  rw [e, lintegral_indicator_one measurableSet_Ici]

lemma ite_Ici_meas (z : ℝ) : Measurable (fun x : ℝ => if z ≤ x then (1 : ℝ≥0∞) else 0) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Wald's identity over one clearing cycle, on the canonical space. -/
lemma lint_cycle_nu {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hq : μ (Set.Iio z) < 1) (G : ℕ → ℝ → ℝ≥0∞) (hG : ∀ i, Measurable (G i)) :
    ∫⁻ c, ∑ i ∈ Finset.range (Ncy z c), G i (c i) ∂νμ =
      ∑' i, (∫⁻ x, G i x ∂μ) * μ (Set.Iio z) ^ i := by
  have hF : Measurable (fun c : ℕ → ℝ => ∑ i ∈ Finset.range (Ncy z c), G i (c i)) :=
    meas_comp_nat (g := fun n (c : ℕ → ℝ) => ∑ i ∈ Finset.range n, G i (c i))
      (fun n => Finset.measurable_sum _ fun i _ => (hG i).comp (measurable_pi_apply i))
      (Ncy_meas z)
  rw [← lint_path0 S _ hF]
  exact lint_cycle_sum S z hq G hG

lemma lint_Ncy_nu {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hq : μ (Set.Iio z) < 1) :
    ∫⁻ c, (Ncy z c : ℝ≥0∞) ∂νμ = (μ (Set.Ici z))⁻¹ := by
  rw [← lint_Ncy S z hq]
  exact (lint_path0 S (fun c => (Ncy z c : ℝ≥0∞)) (measurable_from_nat.comp (Ncy_meas z))).symm

lemma tsum_succ_geom (r : ℝ≥0∞) (hr : r < 1) :
    ∑' i : ℕ, ((i : ℝ≥0∞) + 1) * r ^ i = ((1 - r)⁻¹) ^ 2 := by
  have hr' : r ≠ ⊤ := ne_top_of_lt hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r.toReal := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact ENNReal.toReal_nonneg
  have hρ1 : ρ < 1 := by
    rw [hρ]
    have := (ENNReal.toReal_lt_toReal hr' ENNReal.one_ne_top).2 hr
    simpa using this
  have hrr : r = ENNReal.ofReal ρ := by rw [hρ, ENNReal.ofReal_toReal hr']
  have hnorm : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hs := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
  have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm).summable
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hs hsum
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum
  rw [hs] at h1
  have e1 : ∀ n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ n) = ((n : ℝ≥0∞) + 1) * r ^ n := by
    intro n
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ0, ← hrr,
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  simp_rw [e1] at h1
  rw [← h1]
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow h1ρ.le,
    ENNReal.ofReal_sub _ hρ0, ENNReal.ofReal_one, ← hrr, ENNReal.inv_pow]

lemma sq_le_two_sum (n : ℕ) : n ^ 2 ≤ 2 * ∑ i ∈ Finset.range n, (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

lemma lint_Ncy_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hq : μ (Set.Iio z) < 1) :
    ∫⁻ c, (Ncy z c : ℝ≥0∞) ^ 2 ∂νμ ≤ 2 * ((μ (Set.Ici z))⁻¹) ^ 2 := by
  have h := lint_cycle_nu S z hq (fun i _ => (i : ℝ≥0∞) + 1) (fun i => measurable_const)
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [tsum_succ_geom _ hq, prob_Ici_eq] at h
  have hF : Measurable (fun c : ℕ → ℝ => ∑ i ∈ Finset.range (Ncy z c), ((i : ℝ≥0∞) + 1)) :=
    meas_comp_nat (g := fun n (_ : ℕ → ℝ) => ∑ i ∈ Finset.range n, ((i : ℝ≥0∞) + 1))
      (fun n => measurable_const) (Ncy_meas z)
  calc ∫⁻ c, (Ncy z c : ℝ≥0∞) ^ 2 ∂νμ
      ≤ ∫⁻ c, 2 * ∑ i ∈ Finset.range (Ncy z c), ((i : ℝ≥0∞) + 1) ∂νμ := by
        refine lintegral_mono fun c => ?_
        have h' := (Nat.cast_le (α := ℝ≥0∞)).mpr (sq_le_two_sum (Ncy z c))
        push_cast at h'
        exact h'
    _ = 2 * ∫⁻ c, ∑ i ∈ Finset.range (Ncy z c), ((i : ℝ≥0∞) + 1) ∂νμ :=
        lintegral_const_mul _ hF
    _ = 2 * ((μ (Set.Ici z))⁻¹) ^ 2 := by rw [h]

/-! ### Almost every draw sequence is nonnegative and clears infinitely often -/

/-- A draw sequence is good if it is nonnegative and has a draw `≥ z` after every position. -/
def Good (z : ℝ) (c : ℕ → ℝ) : Prop := (∀ t, 0 ≤ c t) ∧ ∀ a, ∃ k, z ≤ c (a + k)

lemma good_meas (z : ℝ) : MeasurableSet {c : ℕ → ℝ | Good z c} := by
  have e : {c : ℕ → ℝ | Good z c} =
      (⋂ t, {c : ℕ → ℝ | 0 ≤ c t}) ∩ ⋂ a, ⋃ k, {c : ℕ → ℝ | z ≤ c (a + k)} := by
    ext c
    simp [Good]
  rw [e]
  exact (MeasurableSet.iInter fun t => measurableSet_le measurable_const (measurable_pi_apply t)).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iUnion fun k =>
      measurableSet_le measurable_const (measurable_pi_apply _))

lemma ae_good_env {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) (z : ℝ)
    (hq : μ (Set.Iio z) < 1) : ∀ᵐ ω ∂S.P, Good z (fun t => S.D t ω) := by
  have h1 := demand_ae_nonneg hμ S
  have h2 : ∀ᵐ ω ∂S.P, ∀ a, ∃ k, z ≤ S.D (a + k) ω := ae_all_iff.2 fun a => ae_clear S z hq a
  filter_upwards [h1, h2] with ω h1 h2
  exact ⟨h1, h2⟩

lemma ae_good_nu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (z : ℝ) (hq : μ (Set.Iio z) < 1) : ∀ᵐ c ∂νμ, Good z c := by
  rw [← law_path0 S, ae_map_iff (measurable_pi_lambda _ fun t => demand_meas S t).aemeasurable
    (good_meas z)]
  exact ae_good_env hμ S z hq

lemma prob_noclear_nu {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (k : ℕ) : νμ {c : ℕ → ℝ | ∀ t < k, c t < z} = μ (Set.Iio z) ^ k := by
  have hs : MeasurableSet {c : ℕ → ℝ | ∀ t < k, c t < z} := by
    have e : {c : ℕ → ℝ | ∀ t < k, c t < z} = ⋂ t ∈ Finset.range k, {c : ℕ → ℝ | c t < z} := by
      ext c; simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun t _ => measurableSet_lt (measurable_pi_apply t)
      measurable_const
  rw [← law_path0 S, Measure.map_apply (measurable_pi_lambda _ fun t => demand_meas S t) hs]
  simpa using noclear_prob' S z 0 k

/-! ## Part 3: the renewal identity for the expiry rate, and the cost of one iteration -/

lemma fg_le (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (hs : 0 ≤ s)
    (k : ℕ) : fg m d s k ≤ s := by
  unfold fg
  obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
  rcases Nat.lt_or_ge (k + 1) m with hk | hk
  · rw [h0 _ _ hk, h0 _ _ (by omega)]
    linarith
  · rw [h1 _ _ hk, show k + 1 - 1 = k by omega]
    have hmono := pack_mono m hm d (fun _ => s) (show k + 1 - m ≤ k by omega)
    have hsur : windowSurplus m d (fun _ => s) (k + 1 - m) ≤ s := by
      unfold windowSurplus
      have : 0 ≤ ∑ j ∈ Finset.range m, d (k + 1 - m + j) := Finset.sum_nonneg fun j _ => hd _
      linarith
    have := max_le (show packing m k d (fun _ => s) ≤ packing m k d (fun _ => s) + s by linarith)
      (show packing m (k + 1 - m) d (fun _ => s) + windowSurplus m d (fun _ => s) (k + 1 - m) ≤
        packing m k d (fun _ => s) + s by linarith)
    linarith

lemma pack_telescope (m : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    packing m n c (fun _ => s) = ∑ k ∈ Finset.range n, fg m c s k := by
  unfold fg
  rw [Finset.sum_range_sub (fun k => packing m k c (fun _ => s)) n,
    (packing_recursion m hm c).1 _ 0 (by omega), sub_zero]

/-- Increment at step `i` on paths with no clearing (by `z`) before `i`. -/
noncomputable def Psi (m : ℕ) (z s : ℝ) (i : ℕ) (c : ℕ → ℝ) : ℝ :=
  if ∀ t < i, c t < z then fg m c s i else 0

lemma noclear_set_meas (z : ℝ) (i : ℕ) : MeasurableSet {c : ℕ → ℝ | ∀ t < i, c t < z} := by
  have e : {c : ℕ → ℝ | ∀ t < i, c t < z} = ⋂ t ∈ Finset.range i, {c : ℕ → ℝ | c t < z} := by
    ext c
    simp
  rw [e]
  exact Finset.measurableSet_biInter _ fun t _ =>
    measurableSet_lt (measurable_pi_apply t) measurable_const

lemma Psi_meas (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) (i : ℕ) : Measurable (Psi m z s i) := by
  unfold Psi
  exact Measurable.ite (noclear_set_meas z i) (fg_meas m hm s i) measurable_const

/-- Decomposition of an increment by the last clearing day before it. -/
lemma fg_decomp (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) {s z : ℝ} (hsz : s ≤ z)
    (k : ℕ) :
    ENNReal.ofReal (fg m d s k) =
      ∑ j ∈ Finset.range k, (if z ≤ d j then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Psi m z s (k - j - 1) (fun i => d (i + (j + 1)))) +
      ENNReal.ofReal (Psi m z s k d) := by
  by_cases hno : ∀ t < k, d t < z
  · have h1 : ∀ j ∈ Finset.range k, (if z ≤ d j then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Psi m z s (k - j - 1) (fun i => d (i + (j + 1)))) = 0 := by
      intro j hj
      rw [if_neg (not_le.2 (hno j (Finset.mem_range.1 hj))), zero_mul]
    rw [Finset.sum_eq_zero h1, zero_add, Psi, if_pos hno]
  · push_neg at hno
    obtain ⟨J, hJ⟩ : ∃ J, J = (Finset.range k).filter (fun t => z ≤ d t) := ⟨_, rfl⟩
    have hne : J.Nonempty := by
      obtain ⟨t, ht, hzt⟩ := hno
      exact ⟨t, by rw [hJ]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hzt⟩⟩
    obtain ⟨j0, hj0⟩ : ∃ j0, j0 = J.max' hne := ⟨_, rfl⟩
    have hj0J : j0 ∈ J := hj0 ▸ J.max'_mem hne
    rw [hJ] at hj0J
    have hj0k : j0 < k := Finset.mem_range.1 (Finset.mem_filter.1 hj0J).1
    have hzj0 : z ≤ d j0 := (Finset.mem_filter.1 hj0J).2
    have hmax : ∀ t, t < k → z ≤ d t → t ≤ j0 := fun t ht hzt => by
      rw [hj0]
      exact J.le_max' t (by rw [hJ]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hzt⟩)
    have hPsik : Psi m z s k d = 0 := by
      unfold Psi
      rw [if_neg]
      push_neg
      exact ⟨j0, hj0k, hzj0⟩
    rw [hPsik, ENNReal.ofReal_zero, add_zero, Finset.sum_eq_single j0]
    · rw [if_pos hzj0, one_mul]
      congr 1
      unfold Psi
      rw [if_pos]
      · exact fg_reset m hm d hd s hj0k (hsz.trans hzj0)
      · intro t ht
        by_contra hc
        push_neg at hc
        have := hmax (t + (j0 + 1)) (by omega) hc
        omega
    · intro j hj hne'
      by_cases hzj : z ≤ d j
      · have hjle := hmax j (Finset.mem_range.1 hj) hzj
        have hjlt : j < j0 := lt_of_le_of_ne hjle hne'
        rw [if_pos hzj, one_mul]
        unfold Psi
        rw [if_neg, ENNReal.ofReal_zero]
        push_neg
        exact ⟨j0 - j - 1, by omega, by rw [show j0 - j - 1 + (j + 1) = j0 by omega]; exact hzj0⟩
      · rw [if_neg hzj, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 hj0k) h

lemma lint_fg_decomp {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) {s z : ℝ} (hsz : s ≤ z) (k : ℕ) :
    ∫⁻ c, ENNReal.ofReal (fg m c s k) ∂νμ =
      μ (Set.Ici z) * ∑ i ∈ Finset.range k, ∫⁻ c, ENNReal.ofReal (Psi m z s i c) ∂νμ +
        ∫⁻ c, ENNReal.ofReal (Psi m z s k c) ∂νμ := by
  have hPm : ∀ i, Measurable (fun c => ENNReal.ofReal (Psi m z s i c)) := fun i =>
    (Psi_meas m hm z s i).ennreal_ofReal
  have hξ : Measurable (fun ω (t : ℕ) => S.D t ω) := measurable_pi_lambda _ fun t => demand_meas S t
  rw [← lint_path0 S _ ((fg_meas m hm s k).ennreal_ofReal)]
  have hae : ∀ᵐ ω ∂S.P, ENNReal.ofReal (fg m (fun t => S.D t ω) s k) =
      ∑ j ∈ Finset.range k, (if z ≤ S.D j ω then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (Psi m z s (k - j - 1) (fun i => S.D (i + (j + 1)) ω)) +
      ENNReal.ofReal (Psi m z s k (fun t => S.D t ω)) := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    exact fg_decomp m hm (fun t => S.D t ω) hω hsz k
  have hlast : Measurable (fun ω => ENNReal.ofReal (Psi m z s k (fun t => S.D t ω))) :=
    (hPm k).comp hξ
  rw [lintegral_congr_ae hae, lintegral_add_right _ hlast]
  have hmj : ∀ j ∈ Finset.range k, AEMeasurable (fun ω => (if z ≤ S.D j ω then (1 : ℝ≥0∞) else 0) *
      ENNReal.ofReal (Psi m z s (k - j - 1) (fun i => S.D (i + (j + 1)) ω))) S.P := fun j _ =>
    (((ite_Ici_meas z).comp (demand_meas S j)).mul
      ((hPm _).comp (measurable_pi_lambda _ fun t => demand_meas S _))).aemeasurable
  rw [lintegral_finset_sum' _ hmj]
  have hterm : ∀ j ∈ Finset.range k, ∫⁻ ω, (if z ≤ S.D j ω then (1 : ℝ≥0∞) else 0) *
      ENNReal.ofReal (Psi m z s (k - j - 1) (fun i => S.D (i + (j + 1)) ω)) ∂S.P =
      μ (Set.Ici z) * ∫⁻ c, ENNReal.ofReal (Psi m z s (k - 1 - j) c) ∂νμ := by
    intro j _
    rw [lint_pilot S j _ (ite_Ici_meas z) _ (hPm (k - j - 1)), lint_Ici,
      show k - j - 1 = k - 1 - j by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_range_reflect (fun i => ∫⁻ c, ENNReal.ofReal (Psi m z s i c) ∂νμ) k,
    lint_path0 S _ (hPm k)]

lemma lint_Psi_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) {s z : ℝ} (hs : 0 ≤ s) (hq : μ (Set.Iio z) < 1)
    (i : ℕ) :
    ∫⁻ c, ENNReal.ofReal (Psi m z s i c) ∂νμ ≤ ENNReal.ofReal s * μ (Set.Iio z) ^ i := by
  calc ∫⁻ c, ENNReal.ofReal (Psi m z s i c) ∂νμ
      ≤ ∫⁻ c, ENNReal.ofReal s * {c : ℕ → ℝ | ∀ t < i, c t < z}.indicator 1 c ∂νμ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_good_nu hμ S z hq] with c hc
        unfold Psi
        split_ifs with h
        · rw [Set.indicator_of_mem (show c ∈ {c : ℕ → ℝ | ∀ t < i, c t < z} from h),
            Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal (fg_le m hm c hc.1 s hs i)
        · simp
    _ = ENNReal.ofReal s * νμ {c : ℕ → ℝ | ∀ t < i, c t < z} := by
        rw [lintegral_const_mul _ (measurable_one.indicator (noclear_set_meas z i)),
          lintegral_indicator_one (noclear_set_meas z i)]
    _ = ENNReal.ofReal s * μ (Set.Iio z) ^ i := by rw [prob_noclear_nu S z i]

lemma tsum_Psi (m : ℕ) (hm : 1 ≤ m) {z s : ℝ} (hs : 0 ≤ s) (hsz : s ≤ z) (c : ℕ → ℝ)
    (hc : Good z c) :
    ∑' i, ENNReal.ofReal (Psi m z s i c) =
      ENNReal.ofReal (packing m (Ncy z c - 1) c (fun _ => s)) := by
  have hex : ∃ k, z ≤ c k := by
    obtain ⟨k, hk⟩ := hc.2 0
    exact ⟨k, by simpa using hk⟩
  have hN := Ncy_pos z c hex
  rw [tsum_eq_sum (s := Finset.range (Ncy z c)) (fun i hi => ?_)]
  · have e : ∀ i ∈ Finset.range (Ncy z c), ENNReal.ofReal (Psi m z s i c) =
        ENNReal.ofReal (fg m c s i) := by
      intro i hi
      unfold Psi
      rw [if_pos ((lt_Ncy_iff z c hex i).1 (Finset.mem_range.1 hi))]
    rw [Finset.sum_congr rfl e,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => fg_nonneg m hm c hc.1 s hs i),
      ← pack_telescope m hm c s]
    congr 1
    have := pack_clear m hm c hc.1 s (Ncy z c - 1) 0 (hsz.trans (Ncy_clear z c hex))
    rw [show Ncy z c - 1 + 1 + 0 = Ncy z c by omega] at this
    rw [this, (packing_recursion m hm _).1 _ 0 (by omega), add_zero]
  · unfold Psi
    rw [if_neg, ENNReal.ofReal_zero]
    intro h
    exact hi (Finset.mem_range.2 ((lt_Ncy_iff z c hex i).2 h))

/-- Renewal identity: the expiry rate is `q` times the expected packing over one cycle. -/
lemma renewal {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) {s z : ℝ} (hs : 0 ≤ s) (hsz : s ≤ z)
    (hq : μ (Set.Iio z) < 1) (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ c, packing m n c (fun _ => s) ∂νμ) / n) atTop (nhds W)) :
    μ (Set.Ici z) * ∫⁻ c, ENNReal.ofReal (packing m (Ncy z c - 1) c (fun _ => s)) ∂νμ =
      ENNReal.ofReal W := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ≥0∞, ψ = fun i => ∫⁻ c, ENNReal.ofReal (Psi m z s i c) ∂νμ :=
    ⟨_, rfl⟩
  have hsum : ∫⁻ c, ENNReal.ofReal (packing m (Ncy z c - 1) c (fun _ => s)) ∂νμ = ∑' i, ψ i := by
    rw [hψ, ← lintegral_tsum (fun i => (Psi_meas m hm z s i).ennreal_ofReal.aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good_nu hμ S z hq] with c hc
    exact (tsum_Psi m hm hs hsz c hc).symm
  rw [hsum]
  have hae_fg : ∀ k, (fun c => fmin s (fg m c s k)) =ᵐ[νμ] (fun c => fg m c s k) := fun k => by
    filter_upwards [ae_good_nu hμ S z hq] with c hc
    unfold fmin
    rw [max_eq_right (fg_nonneg m hm c hc.1 s hs k), min_eq_right (fg_le m hm c hc.1 s hs k)]
  have hint : ∀ k, Integrable (fun c => fg m c s k) νμ := fun k =>
    (int_bdd ((fmin_meas s).comp (fg_meas m hm s k)) s (fun c => le_min hs (le_max_left _ _))
      (fun c => min_le_left _ _)).congr (hae_fg k)
  have hak : ∀ k, ak μ m s (fmin s) k = ∫ c, fg m c s k ∂νμ := fun k => by
    unfold ak
    exact integral_congr_ae (hae_fg k)
  have hakE : ∀ k, ENNReal.ofReal (ak μ m s (fmin s) k) =
      ∫⁻ c, ENNReal.ofReal (fg m c s k) ∂νμ := fun k => by
    rw [hak k]
    refine ofReal_integral_eq_lintegral_ofReal (hint k) ?_
    filter_upwards [ae_good_nu hμ S z hq] with c hc
    exact fg_nonneg m hm c hc.1 s hs k
  have hrs : (μ (Set.Iio s)).toReal < 1 := by
    have h1 : (μ (Set.Iio s)).toReal ≤ (μ (Set.Iio z)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio hsz))
    have h2 : (μ (Set.Iio z)).toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hq
      simpa using this
    linarith
  obtain ⟨L, hL, hLb⟩ := ak_lim hμ S m hm s (fmin s) (fmin_meas s) s
    (fun x => le_min hs (le_max_left _ _)) (fun x => min_le_left _ _) hrs
  have hces := cesaro_geom _ L s _ ENNReal.toReal_nonneg hrs hs hLb
  have hseq : ∀ n : ℕ, (∫ c, packing m n c (fun _ => s) ∂νμ) / n =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ak μ m s (fmin s) k := by
    intro n
    have e1 : (fun c : ℕ → ℝ => packing m n c (fun _ => s)) =
        fun c => ∑ k ∈ Finset.range n, fg m c s k :=
      funext fun c => pack_telescope m hm c s n
    rw [e1, integral_finset_sum _ (fun k _ => hint k), div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (hak k).symm
  have hLW : L = W := tendsto_nhds_unique hces (hW.congr hseq)
  have hdec : ∀ k, ENNReal.ofReal (ak μ m s (fmin s) k) =
      μ (Set.Ici z) * ∑ i ∈ Finset.range k, ψ i + ψ k := fun k => by
    rw [hakE, hψ]
    exact lint_fg_decomp hμ S m hm hsz k
  have hup : Tendsto (fun k : ℕ => ENNReal.ofReal s * μ (Set.Iio z) ^ k) atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal s)
    simpa using this
  have hψ0 : Tendsto ψ atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => zero_le)
      (fun k => by rw [hψ]; exact lint_Psi_le hμ S m hm hs hq k)
  have hlim1 : Tendsto (fun k => μ (Set.Ici z) * ∑ i ∈ Finset.range k, ψ i + ψ k) atTop
      (nhds (μ (Set.Ici z) * ∑' i, ψ i + 0)) :=
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_nat_tsum ψ)
      (Or.inr (measure_ne_top _ _))).add hψ0
  have hlim2 : Tendsto (fun k => μ (Set.Ici z) * ∑ i ∈ Finset.range k, ψ i + ψ k) atTop
      (nhds (ENNReal.ofReal W)) := by
    have := ENNReal.tendsto_ofReal hL
    rw [hLW] at this
    exact this.congr hdec
  have := tendsto_nhds_unique hlim1 hlim2
  rwa [add_zero] at this

/-! ## Part 4: cost, second moment and draws of one iteration -/

lemma mismatch_nonneg' (μ : Measure ℝ) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s : ℝ) :
    0 ≤ mismatch μ h p s := by
  unfold mismatch
  exact integral_nonneg fun x => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _))

lemma Ici_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {z : ℝ} (hq : μ (Set.Iio z) < 1) :
    μ (Set.Ici z) ≠ 0 := by
  intro h0
  have : μ (Set.Iio z) = 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, h0, tsub_zero]
  rw [this] at hq
  exact lt_irrefl _ hq

lemma ofReal_Ipil_mul (z : ℝ) (c : ℕ → ℝ) (x : ℝ) :
    ENNReal.ofReal (Ipil z c * x) = (if z ≤ c 0 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal x := by
  unfold Ipil
  by_cases h0 : c 0 < z
  · rw [if_pos h0, if_neg (not_le.2 h0)]
    simp
  · rw [if_neg h0, if_pos (not_lt.1 h0)]
    simp

/-- The expected cost charged to one iteration at level `s ∈ [0, z]` is `C(s)`. -/
lemma cycle_cost {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) {s z : ℝ} (hs : 0 ≤ s) (hsz : s ≤ z) (hq : μ (Set.Iio z) < 1)
    (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ c, packing m n c (fun _ => s) ∂νμ) / n) atTop (nhds W)) :
    ∫⁻ c, ENNReal.ofReal (Ipil z c * Kcy m h p w z s (fun i => c (i + 1))) ∂νμ =
      ENNReal.ofReal (mismatch μ h p s + w * W) := by
  have hW0 : 0 ≤ W := ge_of_tendsto' hW fun n =>
    div_nonneg (integral_nonneg fun c => pack_nonneg hm _ _ _) (Nat.cast_nonneg _)
  have hq0 := Ici_ne_zero hq
  simp_rw [ofReal_Ipil_mul]
  rw [lint_pil S _ (ite_Ici_meas z) _ ((Kcy_meas hm h p w z s).ennreal_ofReal), lint_Ici]
  have e2 : ∀ c : ℕ → ℝ, ENNReal.ofReal (Kcy m h p w z s c) =
      ∑ i ∈ Finset.range (Ncy z c), ENNReal.ofReal (lossAt h p s (c i)) +
        ENNReal.ofReal w * ENNReal.ofReal (packing m (Ncy z c - 1) c (fun _ => s)) := by
    intro c
    unfold Kcy
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => lossAt_nonneg hh hp _ _)
      (mul_nonneg hw (pack_nonneg hm _ _ _)), ENNReal.ofReal_sum_of_nonneg
      (fun i _ => lossAt_nonneg hh hp _ _), ENNReal.ofReal_mul hw]
  simp_rw [e2]
  have hGm : ∀ i : ℕ, Measurable (fun x : ℝ => ENNReal.ofReal (lossAt h p s x)) := fun _ =>
    ((lossAt_meas2 h p).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hm1 : Measurable (fun c : ℕ → ℝ =>
      ∑ i ∈ Finset.range (Ncy z c), ENNReal.ofReal (lossAt h p s (c i))) :=
    meas_comp_nat (g := fun n (c : ℕ → ℝ) =>
      ∑ i ∈ Finset.range n, ENNReal.ofReal (lossAt h p s (c i)))
      (fun n => Finset.measurable_sum _ fun i _ => (hGm i).comp (measurable_pi_apply i))
      (Ncy_meas z)
  have hm2 : Measurable (fun c : ℕ → ℝ =>
      ENNReal.ofReal (packing m (Ncy z c - 1) c (fun _ => s))) :=
    (meas_comp_nat (g := fun n (c : ℕ → ℝ) => packing m (n - 1) c (fun _ => s))
      (fun n => pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply k) s
        (n - 1)) (Ncy_meas z)).ennreal_ofReal
  rw [lintegral_add_left hm1, lintegral_const_mul _ hm2,
    lint_cycle_nu S z hq (fun _ x => ENNReal.ofReal (lossAt h p s x)) hGm]
  simp only [mismatch_lintegral μ hint hh hp s]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, prob_Ici_eq]
  have hA : μ (Set.Ici z) * (ENNReal.ofReal (mismatch μ h p s) * (μ (Set.Ici z))⁻¹) =
      ENNReal.ofReal (mismatch μ h p s) := by
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel hq0 (measure_ne_top _ _), mul_one]
  have hB : μ (Set.Ici z) * (ENNReal.ofReal w *
      ∫⁻ c, ENNReal.ofReal (packing m (Ncy z c - 1) c (fun _ => s)) ∂νμ) =
      ENNReal.ofReal (w * W) := by
    rw [mul_left_comm, renewal hμ S m hm hs hsz hq W hW, ← ENNReal.ofReal_mul hw]
  rw [mul_add, hA, hB, ← ENNReal.ofReal_add (mismatch_nonneg' μ hh hp s) (mul_nonneg hw hW0)]

lemma Npil_cast (z : ℝ) (c : ℕ → ℝ) :
    (Npil z c : ℝ≥0∞) = (if z ≤ c 0 then (1 : ℝ≥0∞) else 0) * (Ncy z (fun i => c (i + 1)) : ℝ≥0∞) := by
  unfold Npil
  by_cases h0 : c 0 < z
  · rw [if_pos h0, if_neg (not_le.2 h0)]
    simp
  · rw [if_neg h0, if_pos (not_lt.1 h0)]
    simp

/-- An iteration uses one cycle draw per... on average exactly one draw after its pilot. -/
lemma lint_Npil {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) {z : ℝ}
    (hq : μ (Set.Iio z) < 1) : ∫⁻ c, (Npil z c : ℝ≥0∞) ∂νμ = 1 := by
  simp_rw [Npil_cast]
  have hF : Measurable (fun c : ℕ → ℝ => (Ncy z c : ℝ≥0∞)) := measurable_from_nat.comp (Ncy_meas z)
  rw [lint_pil S _ (ite_Ici_meas z) _ hF, lint_Ici,
    lint_Ncy_nu S z hq, ENNReal.mul_inv_cancel (Ici_ne_zero hq) (measure_ne_top _ _)]

/-- Second moment of the step. -/
lemma lint_Hpil_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s) {z : ℝ} (hq : μ (Set.Iio z) < 1) (s : ℝ) :
    ∫⁻ c, ENNReal.ofReal ((Hpil m h p w z count s c) ^ 2) ∂νμ ≤
      2 * ENNReal.ofReal ((max h p + w / m) ^ 2) * (μ (Set.Ici z))⁻¹ := by
  have hq0 := Ici_ne_zero hq
  have hK0 : 0 ≤ max h p + w / m := add_nonneg (le_max_of_le_left hh) (by positivity)
  have hpt : ∀ c : ℕ → ℝ, ENNReal.ofReal ((Hpil m h p w z count s c) ^ 2) ≤
      ENNReal.ofReal ((max h p + w / m) ^ 2) *
        ((if z ≤ c 0 then (1 : ℝ≥0∞) else 0) * (Ncy z (fun i => c (i + 1)) : ℝ≥0∞) ^ 2) := by
    intro c
    have h1 := Hpil_abs_le hm hh hp hw hcount (z := z) s c
    have h2 : (Hpil m h p w z count s c) ^ 2 ≤ (max h p + w / m) ^ 2 * (Npil z c : ℝ) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_le.1 h1, neg_abs_le (Hpil m h p w z count s c)])
        (le_trans (le_abs_self _) h1)
      nlinarith [this]
    calc ENNReal.ofReal ((Hpil m h p w z count s c) ^ 2)
        ≤ ENNReal.ofReal ((max h p + w / m) ^ 2 * (Npil z c : ℝ) ^ 2) :=
          ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal ((max h p + w / m) ^ 2) * (Npil z c : ℝ≥0∞) ^ 2 := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ = _ := by
          rw [Npil_cast, mul_pow]
          congr 2
          split_ifs <;> simp
  have hmN : Measurable (fun c : ℕ → ℝ => (Ncy z c : ℝ≥0∞) ^ 2) :=
    (measurable_from_nat.comp (Ncy_meas z)).pow_const 2
  calc ∫⁻ c, ENNReal.ofReal ((Hpil m h p w z count s c) ^ 2) ∂νμ
      ≤ ∫⁻ c, ENNReal.ofReal ((max h p + w / m) ^ 2) *
          ((if z ≤ c 0 then (1 : ℝ≥0∞) else 0) * (Ncy z (fun i => c (i + 1)) : ℝ≥0∞) ^ 2) ∂νμ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((max h p + w / m) ^ 2) *
          (μ (Set.Ici z) * ∫⁻ c, (Ncy z c : ℝ≥0∞) ^ 2 ∂νμ) := by
        have hmeas2 : Measurable (fun c : ℕ → ℝ => (if z ≤ c 0 then (1 : ℝ≥0∞) else 0) *
            (Ncy z (fun i => c (i + 1)) : ℝ≥0∞) ^ 2) :=
          ((ite_Ici_meas z).comp (measurable_pi_apply 0)).mul (hmN.comp shift1_meas)
        rw [lintegral_const_mul _ hmeas2, lint_pil S _ (ite_Ici_meas z) _ hmN, lint_Ici]
    _ ≤ ENNReal.ofReal ((max h p + w / m) ^ 2) *
          (μ (Set.Ici z) * (2 * ((μ (Set.Ici z))⁻¹) ^ 2)) := by
        gcongr
        exact lint_Ncy_sq_le S z hq
    _ = 2 * ENNReal.ofReal ((max h p + w / m) ^ 2) * (μ (Set.Ici z))⁻¹ := by
        have hqq : μ (Set.Ici z) * ((μ (Set.Ici z))⁻¹) ^ 2 = (μ (Set.Ici z))⁻¹ := by
          rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel hq0 (measure_ne_top _ _), one_mul]
        rw [mul_left_comm (μ (Set.Ici z)) 2, hqq]
        ring

/-! ## Part 5: the procedure's state, its measurability, and the strong Markov property -/

lemma state_succ (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ) (j : ℕ) :
    calibState m h p w ℓ z η count ξ (j + 1) =
      (max ℓ (min z ((calibState m h p w ℓ z η count ξ j).1 - η * Hpil m h p w z count
        (calibState m h p w ℓ z η count ξ j).1
        (fun k => ξ (k + (calibState m h p w ℓ z η count ξ j).2)))),
       (calibState m h p w ℓ z η count ξ j).2 + 1 +
        Npil z (fun k => ξ (k + (calibState m h p w ℓ z η count ξ j).2))) := by
  simp only [calibState]
  rw [step_shift, next_shift]

lemma state_zero (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ) :
    calibState m h p w ℓ z η count ξ 0 = (ℓ, 0) := by
  simp only [calibState]

lemma state_le (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ) (j : ℕ) :
    (calibState m h p w ℓ z η count ξ j).1 ≤ max ℓ z := by
  cases j with
  | zero => rw [state_zero]; exact le_max_left _ _
  | succ j =>
    rw [state_succ]
    exact max_le_max le_rfl (min_le_left _ _)

lemma state_mem (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ) (j : ℕ)
    (hlz : ℓ ≤ z) : ℓ ≤ (calibState m h p w ℓ z η count ξ j).1 ∧
      (calibState m h p w ℓ z η count ξ j).1 ≤ z := by
  cases j with
  | zero => rw [state_zero]; exact ⟨le_rfl, hlz⟩
  | succ j =>
    rw [state_succ]
    exact ⟨le_max_left _ _, max_le hlz (min_le_left _ _)⟩

lemma state_pos_le (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ)
    (j : ℕ) : (calibState m h p w ℓ z η count ξ j).2 + 1 ≤
      (calibState m h p w ℓ z η count ξ (j + 1)).2 := by
  rw [state_succ]
  omega

lemma shiftN_meas {N : (ℕ → ℝ) → ℕ} (hN : Measurable N) :
    Measurable (fun ξ : ℕ → ℝ => fun k => ξ (k + N ξ)) :=
  meas_comp_nat (g := fun n (ξ : ℕ → ℝ) => fun k => ξ (k + n))
    (fun n => measurable_pi_lambda _ fun k => measurable_pi_apply _) hN

lemma state_meas {m : ℕ} {h p w ℓ z η : ℝ} {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ))) :
    ∀ j, Measurable (fun ξ : ℕ → ℝ => calibState m h p w ℓ z η count ξ j) := by
  intro j
  induction j with
  | zero =>
    simp only [state_zero]
    exact measurable_const
  | succ j ih =>
    have h1 : Measurable (fun ξ : ℕ → ℝ => (calibState m h p w ℓ z η count ξ j).1) :=
      measurable_fst.comp ih
    have h2 : Measurable (fun ξ : ℕ → ℝ => (calibState m h p w ℓ z η count ξ j).2) :=
      measurable_snd.comp ih
    have hsh := shiftN_meas h2
    have hH : Measurable (fun ξ : ℕ → ℝ => Hpil m h p w z count
        (calibState m h p w ℓ z η count ξ j).1
        (fun k => ξ (k + (calibState m h p w ℓ z η count ξ j).2))) :=
      (Hpil_meas hmeas).comp (h1.prodMk hsh)
    have hN : Measurable (fun ξ : ℕ → ℝ =>
        Npil z (fun k => ξ (k + (calibState m h p w ℓ z η count ξ j).2))) :=
      (Npil_meas z).comp hsh
    simp only [state_succ]
    exact (measurable_const.max (measurable_const.min (h1.sub (measurable_const.mul hH)))).prodMk
      ((measurable_of_countable (fun q : ℕ × ℕ => q.1 + 1 + q.2)).comp (h2.prodMk hN))

/-! ### The state depends only on the draws it has used -/

lemma Ncy_congr (z : ℝ) (d d' : ℕ → ℝ) (hex : ∃ k, z ≤ d k) (hagree : ∀ k < Ncy z d, d' k = d k) :
    Ncy z d' = Ncy z d := by
  have hN := Ncy_pos z d hex
  have h := (Ncy_eq_iff z d (Ncy z d) hN).1 rfl
  apply (Ncy_eq_iff z d' (Ncy z d) hN).2
  refine ⟨by rw [hagree _ (by omega)]; exact h.1, fun j hj => ?_⟩
  rw [hagree j (by omega)]
  exact h.2 j hj

lemma pil_congr {m : ℕ} {h p w z : ℝ} {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (c c' : ℕ → ℝ) (hc : ∃ k, z ≤ c (k + 1)) (hagree : ∀ k < 1 + Npil z c, c' k = c k) :
    Npil z c' = Npil z c ∧ ∀ s, Hpil m h p w z count s c' = Hpil m h p w z count s c := by
  have h0 : c' 0 = c 0 := hagree 0 (by omega)
  unfold Npil Hpil
  rw [h0]
  by_cases hz : c 0 < z
  · simp [hz]
  · simp only [if_neg hz]
    have hN : Npil z c = Ncy z (fun i => c (i + 1)) := by unfold Npil; rw [if_neg hz]
    have hag1 : ∀ k < Ncy z (fun i => c (i + 1)), c' (k + 1) = c (k + 1) := fun k hk =>
      hagree (k + 1) (by rw [hN]; omega)
    have hNe : Ncy z (fun i => c' (i + 1)) = Ncy z (fun i => c (i + 1)) :=
      Ncy_congr z (fun i => c (i + 1)) (fun i => c' (i + 1)) hc hag1
    refine ⟨hNe, fun s => ?_⟩
    unfold Hcy
    rw [hNe]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hag1 i (Finset.mem_range.1 hi)]
    · congr 2
      exact hcausal _ _ _ s fun k hk => hag1 k (by omega)

lemma state_congr {m : ℕ} {h p w ℓ z η : ℝ} {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (ξ : ℕ → ℝ) (hξ : ∀ a, ∃ k, z ≤ ξ (a + k)) :
    ∀ j (ζ : ℕ → ℝ), (∀ k < (calibState m h p w ℓ z η count ξ j).2, ζ k = ξ k) →
      calibState m h p w ℓ z η count ζ j = calibState m h p w ℓ z η count ξ j := by
  intro j
  induction j with
  | zero => intro ζ _; rw [state_zero, state_zero]
  | succ j ih =>
    intro ζ hagree
    have hle := state_pos_le m h p w ℓ z η count ξ j
    have hIH := ih ζ fun k hk => hagree k (by omega)
    rw [state_succ] at hagree
    rw [state_succ, state_succ, hIH]
    obtain ⟨pos, hpos⟩ : ∃ pos, pos = (calibState m h p w ℓ z η count ξ j).2 := ⟨_, rfl⟩
    rw [← hpos] at hagree ⊢
    have hc : ∃ k, z ≤ (fun k => ξ (k + pos)) (k + 1) := by
      obtain ⟨k, hk⟩ := hξ (pos + 1)
      exact ⟨k, by simp only; rw [show k + 1 + pos = pos + 1 + k by omega]; exact hk⟩
    have hpc := pil_congr (m := m) (h := h) (p := p) (w := w) hcausal (fun k => ξ (k + pos))
      (fun k => ζ (k + pos)) hc (fun k hk => hagree (k + pos) (by omega))
    rw [hpc.1, hpc.2]

/-- Positions at or after `p` replaced by `z` (a clearing value). -/
noncomputable def trunc (z : ℝ) (p : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ := fun k => if k < p then ξ k else z

lemma trunc_clear (z : ℝ) (p : ℕ) (ξ : ℕ → ℝ) : ∀ a, ∃ k, z ≤ trunc z p ξ (a + k) := fun a =>
  ⟨p, by unfold trunc; rw [if_neg (by omega)]⟩

lemma pos_trunc_iff {m : ℕ} {h p w ℓ z η : ℝ} {count : (ℕ → ℝ) → ℕ → ℝ → ℕ}
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (ξ : ℕ → ℝ) (hξ : ∀ a, ∃ k, z ≤ ξ (a + k)) (j q : ℕ) :
    ((calibState m h p w ℓ z η count (trunc z q ξ) j).2 = q ↔
      (calibState m h p w ℓ z η count ξ j).2 = q) ∧
    ((calibState m h p w ℓ z η count ξ j).2 = q →
      calibState m h p w ℓ z η count (trunc z q ξ) j = calibState m h p w ℓ z η count ξ j) := by
  have hfwd : (calibState m h p w ℓ z η count ξ j).2 = q →
      calibState m h p w ℓ z η count (trunc z q ξ) j = calibState m h p w ℓ z η count ξ j :=
    fun hq => state_congr hcausal ξ hξ j (trunc z q ξ) fun k hk => by
      unfold trunc
      rw [if_pos (by omega)]
  refine ⟨⟨fun hq => ?_, fun hq => by rw [hfwd hq, hq]⟩, hfwd⟩
  have := state_congr (m := m) (h := h) (p := p) (w := w) (ℓ := ℓ) (η := η) hcausal
    (trunc z q ξ) (trunc_clear z q ξ) j ξ fun k hk => by
      unfold trunc
      rw [if_pos (by omega)]
  rw [this, hq]

/-! ### Strong Markov property at the start of each iteration -/

lemma lintegral_indep' {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} {X : Ω → β} (hY : Measurable Y) (hX : Measurable X)
    (hind : IndepFun Y X P) (G : ℝ × β → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G (Y ω, X ω) ∂P = ∫⁻ ω, (∫⁻ x, G (Y ω, x) ∂(P.map X)) ∂P := by
  have hlaw : P.map (fun ω => (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← lintegral_map hG (hY.prodMk hX), hlaw, lintegral_prod _ hG.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' (ν := P.map X) hG) hY]

lemma trunc_meas_F {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (q : ℕ) :
    Measurable[S.𝓕 q] (fun ω => trunc z q (fun t => S.D t ω)) := by
  refine @measurable_pi_lambda S.Ω ℕ (fun _ => ℝ) (S.𝓕 q) (fun _ => inferInstance) _ fun k => ?_
  unfold trunc
  by_cases hk : k < q
  · simp only [if_pos hk]
    exact (S.meas k).mono (S.𝓕.mono (by omega)) le_rfl
  · simp only [if_neg hk]
    exact measurable_const

lemma strong_markov {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ)
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ)))
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (hq : μ (Set.Iio z) < 1) (j : ℕ) (φ : ℝ × (ℕ → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω, φ ((calibState m h p w ℓ z η count (fun t => S.D t ω) j).1,
        fun k => S.D (k + (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2) ω) ∂S.P =
      ∫⁻ ω, ∫⁻ c, φ ((calibState m h p w ℓ z η count (fun t => S.D t ω) j).1, c) ∂νμ ∂S.P := by
  have hst := state_meas (m := m) (h := h) (p := p) (w := w) (ℓ := ℓ) (z := z) (η := η) hmeas j
  obtain ⟨M, hM⟩ : ∃ M, M = max ℓ z := ⟨_, rfl⟩
  -- the encoded past and the integrand
  have hψ : Measurable (fun yc : ℝ × (ℕ → ℝ) => if yc.1 ≤ M then φ yc else 0) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) hφ measurable_const
  have hΛ : ∀ q : ℕ, Measurable (fun ζ : ℕ → ℝ =>
      if (calibState m h p w ℓ z η count ζ j).2 = q then
        (calibState m h p w ℓ z η count ζ j).1 else M + 1) := fun q =>
    Measurable.ite ((measurableSet_singleton q).preimage (measurable_snd.comp hst))
      (measurable_fst.comp hst) measurable_const
  have hξ : Measurable (fun ω (t : ℕ) => S.D t ω) := measurable_pi_lambda _ fun t => demand_meas S t
  have hG : ∀ q : ℕ, Measurable (fun ω (k : ℕ) => S.D (k + q) ω) := fun q =>
    measurable_pi_lambda _ fun k => demand_meas S _
  have hYF : ∀ q : ℕ, Measurable[S.𝓕 q] (fun ω =>
      if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
        (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) :=
    fun q => (hΛ q).comp (trunc_meas_F S z q)
  have hY : ∀ q : ℕ, Measurable (fun ω =>
      if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
        (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) :=
    fun q => (hYF q).mono (S.𝓕.le q) le_rfl
  -- pointwise identities on good paths
  have hsM : ∀ ξ : ℕ → ℝ, (calibState m h p w ℓ z η count ξ j).1 ≤ M := fun ξ => by
    rw [hM]; exact state_le m h p w ℓ z η count ξ j
  have hgood := ae_good_env hμ S z hq
  have hsel : ∀ ω, Good z (fun t => S.D t ω) → ∀ q : ℕ,
      (if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
        (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) =
      (if (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2 = q then
        (calibState m h p w ℓ z η count (fun t => S.D t ω) j).1 else M + 1) := by
    intro ω hω q
    have key := pos_trunc_iff (m := m) (h := h) (p := p) (w := w) (ℓ := ℓ) (η := η) hcausal
      (fun t => S.D t ω) hω.2 j q
    by_cases hq' : (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2 = q
    · rw [if_pos (key.1.2 hq'), if_pos hq', key.2 hq']
    · rw [if_neg (fun h' => hq' (key.1.1 h')), if_neg hq']
  have hsum : ∀ ω, ∀ F : ℝ × (ℕ → ℝ) → ℝ≥0∞, ∀ c : ℕ → ℕ → ℝ,
      (∑' q : ℕ, (if (if (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2 = q then
        (calibState m h p w ℓ z η count (fun t => S.D t ω) j).1 else M + 1) ≤ M then
          F ((if (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2 = q then
            (calibState m h p w ℓ z η count (fun t => S.D t ω) j).1 else M + 1), c q) else 0)) =
      F ((calibState m h p w ℓ z η count (fun t => S.D t ω) j).1,
        c (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2) := by
    intro ω F c
    rw [tsum_eq_single (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2]
    · rw [if_pos rfl, if_pos (hsM _)]
    · intro q hq'
      rw [if_neg (Ne.symm hq'), if_neg (by linarith)]
  -- main chain
  have hpath : ∀ q : ℕ, ∫⁻ ω, (if (if (calibState m h p w ℓ z η count
        (trunc z q (fun t => S.D t ω)) j).2 = q then
        (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) ≤ M then
        φ ((if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
          (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1),
          fun k => S.D (k + q) ω) else 0) ∂S.P =
      ∫⁻ ω, ∫⁻ c, (if (if (calibState m h p w ℓ z η count
        (trunc z q (fun t => S.D t ω)) j).2 = q then
        (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) ≤ M then
        φ ((if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
          (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1), c)
          else 0) ∂νμ ∂S.P := by
    intro q
    have hind := indep_future_env S q _ (hYF q) (f := id) measurable_id
      (G := fun ω (k : ℕ) => S.D (k + q) ω) (fun M' hM' => measurable_pi_lambda _ fun k => by
        rw [show k + q = q + k by omega]; exact hM' k)
    have := lintegral_indep' (hY q) (hG q) hind _ hψ
    rw [demand_law_shift S q] at this
    exact this
  calc ∫⁻ ω, φ ((calibState m h p w ℓ z η count (fun t => S.D t ω) j).1,
        fun k => S.D (k + (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2) ω) ∂S.P
      = ∫⁻ ω, ∑' q : ℕ, (if (if (calibState m h p w ℓ z η count
          (trunc z q (fun t => S.D t ω)) j).2 = q then
          (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) ≤ M then
          φ ((if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
            (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1),
            fun k => S.D (k + q) ω) else 0) ∂S.P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgood] with ω hω
        simp_rw [hsel ω hω]
        exact (hsum ω φ (fun q k => S.D (k + q) ω)).symm
    _ = ∑' q : ℕ, ∫⁻ ω, (if (if (calibState m h p w ℓ z η count
          (trunc z q (fun t => S.D t ω)) j).2 = q then
          (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) ≤ M then
          φ ((if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
            (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1),
            fun k => S.D (k + q) ω) else 0) ∂S.P :=
        lintegral_tsum fun q => (hψ.comp ((hY q).prodMk (hG q))).aemeasurable
    _ = ∑' q : ℕ, ∫⁻ ω, ∫⁻ c, (if (if (calibState m h p w ℓ z η count
          (trunc z q (fun t => S.D t ω)) j).2 = q then
          (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) ≤ M then
          φ ((if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
            (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1), c)
            else 0) ∂νμ ∂S.P := tsum_congr hpath
    _ = ∫⁻ ω, ∑' q : ℕ, ∫⁻ c, (if (if (calibState m h p w ℓ z η count
          (trunc z q (fun t => S.D t ω)) j).2 = q then
          (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1) ≤ M then
          φ ((if (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).2 = q then
            (calibState m h p w ℓ z η count (trunc z q (fun t => S.D t ω)) j).1 else M + 1), c)
            else 0) ∂νμ ∂S.P :=
        (lintegral_tsum fun q => ((Measurable.lintegral_prod_right'
          (ν := Measure.infinitePi fun _ : ℕ => μ) hψ).comp (hY q)).aemeasurable).symm
    _ = ∫⁻ ω, ∫⁻ c, φ ((calibState m h p w ℓ z η count (fun t => S.D t ω) j).1, c) ∂νμ ∂S.P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgood] with ω hω
        simp_rw [hsel ω hω]
        rw [tsum_eq_single (calibState m h p w ℓ z η count (fun t => S.D t ω) j).2]
        · simp only [if_pos rfl, ite_true, if_pos (hsM (fun t => S.D t ω))]
        · intro q hq'
          have hM1 : ¬ (M + 1 ≤ M) := by linarith
          simp only [if_neg (Ne.symm hq'), if_neg hM1, lintegral_zero]

/-! ## Part 6: projected stochastic subgradient descent -/

lemma proj_sq_le (ℓ z u x : ℝ) (hu : ℓ ≤ u ∧ u ≤ z) :
    (max ℓ (min z x) - u) ^ 2 ≤ (x - u) ^ 2 := by
  apply sq_le_sq.2
  rcases le_total z x with hzx | hxz
  · rw [min_eq_left hzx, max_eq_right (hu.1.trans hu.2), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hxz]
    rcases le_total ℓ x with hℓx | hxℓ
    · rw [max_eq_right hℓx]
    · rw [max_eq_left hxℓ, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- The descent inequality of one iteration, in expectation. -/
lemma sgd_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν]
    (s : ℕ → Ω → ℝ) (c : ℕ → Ω → ℕ → ℝ) (hs : ∀ j, Measurable (s j))
    (hc : ∀ j, Measurable (c j)) {ℓ z η u : ℝ} (hη : 0 < η) (hu : ℓ ≤ u ∧ u ≤ z)
    (hsm : ∀ j ω, ℓ ≤ s j ω ∧ s j ω ≤ z)
    (Hf Kf : ℝ → (ℕ → ℝ) → ℝ) (hHf : Measurable (fun x : ℝ × (ℕ → ℝ) => Hf x.1 x.2))
    (hKu : Measurable (fun c' => Kf u c'))
    (hrec : ∀ j ω, s (j + 1) ω = max ℓ (min z (s j ω - η * Hf (s j ω) (c j ω))))
    (hSM : ∀ j (φ : ℝ × (ℕ → ℝ) → ℝ≥0∞), Measurable φ →
      ∫⁻ ω, φ (s j ω, c j ω) ∂P = ∫⁻ ω, ∫⁻ c', φ (s j ω, c') ∂ν ∂P)
    (hK0 : ∀ x c', 0 ≤ Kf x c') (hsub : ∀ x c', Kf x c' ≤ Hf x c' * (x - u) + Kf u c')
    (Cf : ℝ → ℝ)
    (hCf : ∀ x, ℓ ≤ x → x ≤ z → ∫⁻ c', ENNReal.ofReal (Kf x c') ∂ν = ENNReal.ofReal (Cf x))
    (G2 : ℝ) (hG2 : ∀ x, ∫⁻ c', ENNReal.ofReal (Hf x c' ^ 2) ∂ν ≤ ENNReal.ofReal G2) (j : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((s (j + 1) ω - u) ^ 2) ∂P +
        ENNReal.ofReal (2 * η) * ∫⁻ ω, ENNReal.ofReal (Cf (s j ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((s j ω - u) ^ 2) ∂P +
        (ENNReal.ofReal (η ^ 2 * G2) + ENNReal.ofReal (2 * η) * ENNReal.ofReal (Cf u)) := by
  have hη2 : (0 : ℝ) ≤ 2 * η := by linarith
  have hmH : Measurable (fun ω => Hf (s j ω) (c j ω)) := hHf.comp ((hs j).prodMk (hc j))
  have hmA : Measurable (fun ω => ENNReal.ofReal (Hf (s j ω) (c j ω) * (s j ω - u) +
      Kf u (c j ω))) :=
    ((hmH.mul ((hs j).sub_const u)).add (hKu.comp (hc j))).ennreal_ofReal
  have hmH2 : Measurable (fun ω => ENNReal.ofReal (Hf (s j ω) (c j ω) ^ 2)) :=
    (hmH.pow_const 2).ennreal_ofReal
  have hmKu : Measurable (fun ω => ENNReal.ofReal (Kf u (c j ω))) :=
    (hKu.comp (hc j)).ennreal_ofReal
  have hmS1 : Measurable (fun ω => ENNReal.ofReal ((s (j + 1) ω - u) ^ 2)) :=
    (((hs (j + 1)).sub_const u).pow_const 2).ennreal_ofReal
  have hmS0 : Measurable (fun ω => ENNReal.ofReal ((s j ω - u) ^ 2)) :=
    (((hs j).sub_const u).pow_const 2).ennreal_ofReal
  -- pathwise inequality
  have hpt : ∀ ω, ENNReal.ofReal ((s (j + 1) ω - u) ^ 2) + ENNReal.ofReal (2 * η) *
      ENNReal.ofReal (Hf (s j ω) (c j ω) * (s j ω - u) + Kf u (c j ω)) ≤
      ENNReal.ofReal ((s j ω - u) ^ 2) + ENNReal.ofReal (η ^ 2) *
        ENNReal.ofReal (Hf (s j ω) (c j ω) ^ 2) + ENNReal.ofReal (2 * η) *
        ENNReal.ofReal (Kf u (c j ω)) := by
    intro ω
    have hA : 0 ≤ Hf (s j ω) (c j ω) * (s j ω - u) + Kf u (c j ω) :=
      (hK0 _ _).trans (hsub _ _)
    have hproj := proj_sq_le ℓ z u (s j ω - η * Hf (s j ω) (c j ω)) hu
    rw [← hrec j ω] at hproj
    have hreal : (s (j + 1) ω - u) ^ 2 +
        2 * η * (Hf (s j ω) (c j ω) * (s j ω - u) + Kf u (c j ω)) ≤
        (s j ω - u) ^ 2 + η ^ 2 * Hf (s j ω) (c j ω) ^ 2 + 2 * η * Kf u (c j ω) := by
      nlinarith [hproj]
    rw [← ENNReal.ofReal_mul hη2, ← ENNReal.ofReal_mul (sq_nonneg η),
      ← ENNReal.ofReal_mul hη2, ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hη2 hA),
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg η) (sq_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg η) (sq_nonneg _)))
        (mul_nonneg hη2 (hK0 _ _))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hint := lintegral_mono (μ := P) hpt
  have hm3 : Measurable (fun ω => ENNReal.ofReal ((s j ω - u) ^ 2) +
      ENNReal.ofReal (η ^ 2) * ENNReal.ofReal (Hf (s j ω) (c j ω) ^ 2)) :=
    hmS0.add (measurable_const.mul hmH2)
  rw [lintegral_add_left hmS1, lintegral_const_mul _ hmA, lintegral_add_left hm3,
    lintegral_add_left hmS0, lintegral_const_mul _ hmH2, lintegral_const_mul _ hmKu] at hint
  -- the three expectations via the strong Markov property
  have hEA : ∫⁻ ω, ENNReal.ofReal (Cf (s j ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Hf (s j ω) (c j ω) * (s j ω - u) + Kf u (c j ω)) ∂P := by
    have hφ : Measurable (fun x : ℝ × (ℕ → ℝ) => ENNReal.ofReal (Hf x.1 x.2 * (x.1 - u) +
        Kf u x.2)) :=
      ((hHf.mul (measurable_fst.sub_const u)).add (hKu.comp measurable_snd)).ennreal_ofReal
    rw [hSM j _ hφ]
    refine lintegral_mono fun ω => ?_
    rw [← hCf _ (hsm j ω).1 (hsm j ω).2]
    exact lintegral_mono fun c' => ENNReal.ofReal_le_ofReal (hsub _ _)
  have hEH : ∫⁻ ω, ENNReal.ofReal (Hf (s j ω) (c j ω) ^ 2) ∂P ≤ ENNReal.ofReal G2 := by
    have hφ : Measurable (fun x : ℝ × (ℕ → ℝ) => ENNReal.ofReal (Hf x.1 x.2 ^ 2)) :=
      (hHf.pow_const 2).ennreal_ofReal
    rw [hSM j _ hφ]
    calc ∫⁻ ω, ∫⁻ c', ENNReal.ofReal (Hf (s j ω) c' ^ 2) ∂ν ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal G2 ∂P := lintegral_mono fun ω => hG2 _
      _ = ENNReal.ofReal G2 := by simp
  have hEK : ∫⁻ ω, ENNReal.ofReal (Kf u (c j ω)) ∂P = ENNReal.ofReal (Cf u) := by
    have hφ : Measurable (fun x : ℝ × (ℕ → ℝ) => ENNReal.ofReal (Kf u x.2)) :=
      (hKu.comp measurable_snd).ennreal_ofReal
    rw [hSM j _ hφ]
    simp only [hCf u hu.1 hu.2, lintegral_const, measure_univ, mul_one]
  calc ∫⁻ ω, ENNReal.ofReal ((s (j + 1) ω - u) ^ 2) ∂P +
        ENNReal.ofReal (2 * η) * ∫⁻ ω, ENNReal.ofReal (Cf (s j ω)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((s (j + 1) ω - u) ^ 2) ∂P + ENNReal.ofReal (2 * η) *
          ∫⁻ ω, ENNReal.ofReal (Hf (s j ω) (c j ω) * (s j ω - u) + Kf u (c j ω)) ∂P := by
        gcongr
    _ ≤ _ := hint
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((s j ω - u) ^ 2) ∂P + ENNReal.ofReal (η ^ 2) *
          ENNReal.ofReal G2 + ENNReal.ofReal (2 * η) * ENNReal.ofReal (Cf u) := by
        rw [hEK]
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (sq_nonneg η), add_assoc]

/-- Summing the descent inequality. -/
lemma sgd_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e cc : ℕ → ℝ≥0∞) (a K : ℝ≥0∞) (hstep : ∀ j, e (j + 1) + a * cc j ≤ e j + K) (n : ℕ) :
    e n + a * ∑ j ∈ Finset.range n, cc j ≤ e 0 + n * K := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    calc e (k + 1) + (a * ∑ j ∈ Finset.range k, cc j + a * cc k)
        = (e (k + 1) + a * cc k) + a * ∑ j ∈ Finset.range k, cc j := by ring
      _ ≤ (e k + K) + a * ∑ j ∈ Finset.range k, cc j := add_le_add (hstep k) le_rfl
      _ = (e k + a * ∑ j ∈ Finset.range k, cc j) + K := by ring
      _ ≤ (e 0 + k * K) + K := add_le_add ih le_rfl
      _ = e 0 + ((k + 1 : ℕ) : ℝ≥0∞) * K := by push_cast; ring

/-! ## Part 7: the long-run cost of a base stock -/

/-- The expiry rate `W(s)` (a limit on the canonical space). -/
noncomputable def Wf (μ : Measure ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ =>
    (∫ c, packing m n c (fun _ => s) ∂(Measure.infinitePi fun _ : ℕ => μ)) / n)

/-- The long-run average cost `C(s) = g(s) + w W(s)` of the base stock `s`. -/
noncomputable def Cf (μ : Measure ℝ) (m : ℕ) (h p w s : ℝ) : ℝ := mismatch μ h p s + w * Wf μ m s

lemma Wf_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => (∫ c, packing m n c (fun _ => s) ∂νμ) / n) atTop
        (nhds (Wf μ m s)) ∧
      Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n) atTop
        (nhds (Wf μ m s)) ∧
      avgCost S m h p w (fun _ _ => s) = ENNReal.ofReal (Cf μ m h p w s) := by
  obtain ⟨W, hW, hC⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S s hs
  have e : ∀ n : ℕ, (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) =
      ∫ c, packing m n c (fun _ => s) ∂νμ := fun n =>
    integral_path0 S (fun c => packing m n c (fun _ => s))
      (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply k) s n)
  have hW' : Tendsto (fun n : ℕ => (∫ c, packing m n c (fun _ => s) ∂νμ) / n) atTop (nhds W) :=
    hW.congr fun n => by rw [e n]
  have hWf : Wf μ m s = W := hW'.limUnder_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hWf]; exact hW'
  · rw [hWf]; exact hW
  · rw [hC, Cf, hWf]

lemma Wf_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ Wf μ m s :=
  ge_of_tendsto' (Wf_spec hμ hint m hm one_pos one_pos le_rfl S s hs).1 fun n =>
    div_nonneg (integral_nonneg fun c => pack_nonneg hm _ _ _) (Nat.cast_nonneg _)

lemma Wf_shape {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) :
    MonotoneOn (Wf μ m) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (Wf μ m) ∧
      ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → Wf μ m s' - Wf μ m s ≤ (s' - s) / m :=
  expiry_rate_shape μ hμ hint m hm S (Wf μ m) fun s hs =>
    (Wf_spec hμ hint m hm one_pos one_pos le_rfl S s hs).2.1

/-- Pathwise: raising the level from `u` to `v` raises the packing by at most `v - u` per
period with demand below `v`. -/
lemma pack_diff_le (m : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) {u v : ℝ} (huv : u ≤ v)
    (n : ℕ) :
    packing m n c (fun _ => v) - packing m n c (fun _ => u) ≤
      (v - u) * ∑ i ∈ Finset.range n, (if c i < v then (1 : ℝ) else 0) := by
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm c (fun _ => v)
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  obtain ⟨J', hJ'd⟩ : ∃ J', J' = J.filter (fun i => 0 < windowSurplus m c (fun _ => v) i) :=
    ⟨_, rfl⟩
  have hJ'mem : J' ∈ windowCollections m n := by
    refine ⟨fun i hi => hJ'.1 i ?_, fun i hi j hj hij => hJ'.2 i ?_ j ?_ hij⟩ <;>
    · rw [hJ'd] at *
      exact (Finset.mem_filter.1 ‹_›).1
  have hsplit : ∑ i ∈ J, windowSurplus m c (fun _ => v) i ≤
      ∑ i ∈ J', windowSurplus m c (fun _ => v) i := by
    rw [hJ'd, ← Finset.sum_filter_add_sum_filter_not J
      (fun i => 0 < windowSurplus m c (fun _ => v) i)]
    have : ∑ i ∈ J.filter (fun i => ¬ 0 < windowSurplus m c (fun _ => v) i),
        windowSurplus m c (fun _ => v) i ≤ 0 :=
      Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
    linarith
  have hu := le_packing hm c (fun _ => u) hJ'mem
  have e2 : ∑ i ∈ J', windowSurplus m c (fun _ => u) i =
      ∑ i ∈ J', windowSurplus m c (fun _ => v) i - (J'.card : ℝ) * (v - u) := by
    unfold windowSurplus
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcard : (J'.card : ℝ) ≤ ∑ i ∈ Finset.range n, (if c i < v then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    have hsub : J' ⊆ (Finset.range n).filter (fun i => c i < v) := by
      intro i hi
      rw [hJ'd] at hi
      obtain ⟨hiJ, hpos⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hJ'.1 i hiJ; omega), ?_⟩
      unfold windowSurplus at hpos
      have h1 : c (i + 0) ≤ ∑ j ∈ Finset.range m, c (i + j) :=
        Finset.single_le_sum (f := fun j => c (i + j)) (fun j _ => hc _)
          (Finset.mem_range.2 (by omega))
      simp only [add_zero] at h1
      linarith
    exact_mod_cast Finset.card_le_card hsub
  rw [e]
  have := mul_le_mul_of_nonneg_left hcard (sub_nonneg.2 huv)
  linarith

lemma Wf_slope {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : Wf μ m v - Wf μ m u ≤ (v - u) * (μ (Set.Iio v)).toReal := by
  have hv := (Wf_spec hμ hint m hm one_pos one_pos le_rfl S v (hu.trans huv)).2.1
  have hu' := (Wf_spec hμ hint m hm one_pos one_pos le_rfl S u hu).2.1
  have hDint := demand_integrable hint S
  have hPi : ∀ (s : ℝ) (n : ℕ), Integrable (fun ω => packing m n (fun k => S.D k ω)
      (fun _ => s)) S.P := fun s n =>
    pack_integrable hm S.D (demand_meas S) hDint s n
  have hind : ∀ i : ℕ, Integrable (fun ω => if S.D i ω < v then (1 : ℝ) else 0) S.P := fun i =>
    int_bdd (Measurable.ite (measurableSet_lt (demand_meas S i) measurable_const)
      measurable_const measurable_const) 1 (fun ω => by split_ifs <;> norm_num)
      (fun ω => by split_ifs <;> norm_num)
  have hprob : ∀ i : ℕ, ∫ ω, (if S.D i ω < v then (1 : ℝ) else 0) ∂S.P =
      (μ (Set.Iio v)).toReal := by
    intro i
    have e1 : (fun ω => if S.D i ω < v then (1 : ℝ) else 0) =
        (S.D i ⁻¹' Set.Iio v).indicator 1 := by
      funext ω
      by_cases hω : S.D i ω < v
      · rw [if_pos hω, Set.indicator_of_mem (show ω ∈ S.D i ⁻¹' Set.Iio v from hω), Pi.one_apply]
      · rw [if_neg hω, Set.indicator_of_notMem (show ω ∉ S.D i ⁻¹' Set.Iio v from hω)]
    rw [e1, integral_indicator_one ((demand_meas S i) measurableSet_Iio), measureReal_def,
      ← Measure.map_apply (demand_meas S i) measurableSet_Iio, S.law i]
  have hbound : ∀ n : ℕ, (∫ ω, packing m n (fun k => S.D k ω) (fun _ => v) ∂S.P) / n -
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => u) ∂S.P) / n ≤
      (v - u) * (μ (Set.Iio v)).toReal := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, div_zero, sub_zero]
      exact mul_nonneg (sub_nonneg.2 huv) ENNReal.toReal_nonneg
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← sub_div, div_le_iff₀ hn', ← integral_sub (hPi v n) (hPi u n)]
      calc ∫ ω, (packing m n (fun k => S.D k ω) (fun _ => v) -
            packing m n (fun k => S.D k ω) (fun _ => u)) ∂S.P
          ≤ ∫ ω, (v - u) * ∑ i ∈ Finset.range n, (if S.D i ω < v then (1 : ℝ) else 0) ∂S.P := by
            refine integral_mono_ae ((hPi v n).sub (hPi u n))
              ((integrable_finset_sum _ fun i _ => hind i).const_mul _) ?_
            filter_upwards [demand_ae_nonneg hμ S] with ω hω
            exact pack_diff_le m hm (fun k => S.D k ω) hω huv n
        _ = (v - u) * (μ (Set.Iio v)).toReal * n := by
            rw [integral_const_mul, integral_finset_sum _ fun i _ => hind i]
            simp only [hprob, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  exact le_of_tendsto' (hv.sub hu') hbound

/-! ### Continuity and convexity of `C` -/

lemma loss_lip {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a b x : ℝ) :
    |(h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (b - x) + p * max 0 (x - b))| ≤
      (h + p) * |a - b| := by
  have h1 : |max 0 (a - x) - max 0 (b - x)| ≤ |a - b| := by
    have := abs_max_sub_max_le_abs (a - x) (b - x) 0
    rw [max_comm (a - x) 0, max_comm (b - x) 0, show a - x - (b - x) = a - b by ring] at this
    exact this
  have h2 : |max 0 (x - a) - max 0 (x - b)| ≤ |a - b| := by
    have := abs_max_sub_max_le_abs (x - a) (x - b) 0
    rw [max_comm (x - a) 0, max_comm (x - b) 0, show x - a - (x - b) = -(a - b) by ring,
      abs_neg] at this
    exact this
  calc _ = |h * (max 0 (a - x) - max 0 (b - x)) + p * (max 0 (x - a) - max 0 (x - b))| := by
        ring_nf
    _ ≤ |h * (max 0 (a - x) - max 0 (b - x))| + |p * (max 0 (x - a) - max 0 (x - b))| :=
        abs_add_le _ _
    _ ≤ h * |a - b| + p * |a - b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
        gcongr
    _ = (h + p) * |a - b| := by ring

lemma mismatch_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a b : ℝ) :
    |mismatch μ h p a - mismatch μ h p b| ≤ (h + p) * |a - b| := by
  unfold mismatch
  rw [← integral_sub (loss_integrable μ hint hh hp a) (loss_integrable μ hint hh hp b)]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := (h + p) * |a - b|)
    (f := fun x => (h * max 0 (a - x) + p * max 0 (x - a)) -
      (h * max 0 (b - x) + p * max 0 (x - b)))
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact loss_lip hh hp a b x)
  simpa [Real.norm_eq_abs] using this

lemma Cf_clamp_cont {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (S : DemandEnv μ) : Continuous (fun s => Cf μ m h p w (max 0 s)) := by
  obtain ⟨hmono, -, hslope⟩ := Wf_shape hμ hint m hm S
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hW : ∀ a b : ℝ, |Wf μ m (max 0 a) - Wf μ m (max 0 b)| ≤ |a - b| / m := by
    intro a b
    have hab : |max 0 a - max 0 b| ≤ |a - b| := by
      have := abs_max_sub_max_le_abs a b 0
      rwa [max_comm a 0, max_comm b 0] at this
    rcases le_total (max 0 a) (max 0 b) with h1 | h1
    · have e1 := hslope _ _ (le_max_left 0 a) h1
      have e2 := hmono (Set.mem_Ici.2 (le_max_left 0 a)) (Set.mem_Ici.2 (le_max_left 0 b)) h1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      calc _ ≤ (max 0 b - max 0 a) / m := e1
        _ ≤ |a - b| / m := by
          gcongr
          rw [abs_sub_comm] at hab
          exact (le_abs_self _).trans hab
    · have e1 := hslope _ _ (le_max_left 0 b) h1
      have e2 := hmono (Set.mem_Ici.2 (le_max_left 0 b)) (Set.mem_Ici.2 (le_max_left 0 a)) h1
      rw [abs_of_nonneg (by linarith)]
      calc _ ≤ (max 0 a - max 0 b) / m := e1
        _ ≤ |a - b| / m := by
          gcongr
          exact (le_abs_self _).trans hab
  have hlip : ∀ a b : ℝ, dist (Cf μ m h p w (max 0 a)) (Cf μ m h p w (max 0 b)) ≤
      ((h + p) + w / m) * dist a b := by
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    unfold Cf
    have hab : |max 0 a - max 0 b| ≤ |a - b| := by
      have := abs_max_sub_max_le_abs a b 0
      rwa [max_comm a 0, max_comm b 0] at this
    have h1 := mismatch_lip μ hint hh hp (max 0 a) (max 0 b)
    have h2 := hW a b
    calc |mismatch μ h p (max 0 a) + w * Wf μ m (max 0 a) -
          (mismatch μ h p (max 0 b) + w * Wf μ m (max 0 b))|
        = |(mismatch μ h p (max 0 a) - mismatch μ h p (max 0 b)) +
            w * (Wf μ m (max 0 a) - Wf μ m (max 0 b))| := by ring_nf
      _ ≤ |mismatch μ h p (max 0 a) - mismatch μ h p (max 0 b)| +
            |w * (Wf μ m (max 0 a) - Wf μ m (max 0 b))| := abs_add_le _ _
      _ ≤ (h + p) * |a - b| + w * (|a - b| / m) := by
          rw [abs_mul, abs_of_nonneg hw]
          gcongr
          exact h1.trans (by gcongr)
      _ = ((h + p) + w / m) * |a - b| := by ring
  have hK : 0 ≤ (h + p) + w / m := by positivity
  exact (LipschitzWith.of_dist_le_mul (K := ⟨(h + p) + w / m, hK⟩) hlip).continuous

lemma mismatch_convex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) : ConvexOn ℝ Set.univ (mismatch μ h p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold mismatch
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((loss_integrable μ hint hh hp x).const_mul a)
      ((loss_integrable μ hint hh hp y).const_mul b)]
  refine integral_mono (loss_integrable μ hint hh hp _)
    (((loss_integrable μ hint hh hp x).const_mul a).add
      ((loss_integrable μ hint hh hp y).const_mul b)) fun t => ?_
  have hc : ∀ A B : ℝ, max 0 (a * A + b * B) ≤ a * max 0 A + b * max 0 B := fun A B =>
    max_le (by positivity) (by nlinarith [le_max_right 0 A, le_max_right 0 B])
  have e1 : a * x + b * y - t = a * (x - t) + b * (y - t) := by
    have : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    linarith
  have e2 : t - (a * x + b * y) = a * (t - x) + b * (t - y) := by
    have : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    linarith
  rw [e1, e2]
  have := hc (x - t) (y - t)
  have := hc (t - x) (t - y)
  nlinarith

lemma Cf_convex {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (S : DemandEnv μ) : ConvexOn ℝ (Set.Ici 0) (Cf μ m h p w) := by
  obtain ⟨-, hWc, -⟩ := Wf_shape hμ hint m hm S
  have h1 := mismatch_convex μ hint hh hp
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have m1 := h1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have m2 := hWc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at m1 m2 ⊢
  unfold Cf
  have m3 := mul_le_mul_of_nonneg_left m2 hw
  have e : a * (mismatch μ h p x + w * Wf μ m x) + b * (mismatch μ h p y + w * Wf μ m y) =
      (a * mismatch μ h p x + b * mismatch μ h p y) + w * (a * Wf μ m x + b * Wf μ m y) := by
    ring
  rw [e]
  linarith

lemma Cf_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Cf μ m h p w s :=
  add_nonneg (mismatch_nonneg' μ hh hp s) (mul_nonneg hw (Wf_nonneg hμ hint m hm S s hs))

/-! ## Part 8: the search interval, comparison of levels, the menu bound, Theorem 1, draws -/

lemma calibLow_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {h p w : ℝ} (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) :
    0 ≤ calibLow μ h p w ∧ p / (p + h + w) ≤ μ.real (Set.Iic (calibLow μ h p w)) ∧
      μ.real (Set.Iio (calibLow μ h p w)) ≤ p / (p + h + w) := by
  obtain ⟨a, ha⟩ : ∃ a, a = p / (p + h + w) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos hp (by linarith)
  have ha1 : a < 1 := by rw [ha]; exact (div_lt_one (by linarith)).2 (by linarith)
  rw [← ha]
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {y : ℝ | a ≤ (μ (Set.Iic y)).toReal} := ⟨_, rfl⟩
  have hl : calibLow μ h p w = sInf A := by rw [hA, ha]; rfl
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hAne : A.Nonempty := by
    have h1 : ∀ᶠ y in atTop, a < cdf μ y := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds ha1)
    obtain ⟨y, hy⟩ := h1.exists
    exact ⟨y, by rw [hA]; show a ≤ _; rw [hcdf]; exact hy.le⟩
  have hlow : ∀ y ∈ A, 0 ≤ y := by
    intro y hy
    rw [hA] at hy
    by_contra hneg
    push_neg at hneg
    have h0 : μ (Set.Iic y) = 0 := measure_mono_null (fun x hx => lt_of_le_of_lt hx hneg) hμ
    have : a ≤ (μ (Set.Iic y)).toReal := hy
    rw [h0, ENNReal.toReal_zero] at this
    linarith
  have hAbdd : BddBelow A := ⟨0, hlow⟩
  refine ⟨by rw [hl]; exact le_csInf hAne hlow, ?_, ?_⟩
  · rw [hl, ← cdf_eq_real]
    have hcont : ContinuousWithinAt (cdf μ) (Set.Ioi (sInf A)) (sInf A) :=
      ((cdf μ).right_continuous (sInf A)).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto hcont.tendsto (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨b, hbA, hby⟩ := exists_lt_of_csInf_lt hAne (show sInf A < y from hy)
    have h1 : a ≤ cdf μ b := by
      rw [← hcdf]
      rw [hA] at hbA
      exact hbA
    exact h1.trans ((cdf μ).mono hby.le)
  · rw [hl]
    obtain ⟨l, hl'⟩ : ∃ l, l = sInf A := ⟨_, rfl⟩
    rw [← hl']
    have hle : ∀ y < l, μ (Set.Iic y) ≤ ENNReal.ofReal a := by
      intro y hy
      have hnot : y ∉ A := fun hyA => absurd (csInf_le hAbdd hyA) (by rw [← hl']; exact not_le.2 hy)
      have hlt : (μ (Set.Iic y)).toReal < a := by
        by_contra hc
        exact hnot (by rw [hA]; exact not_lt.1 hc)
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha0.le).2 hlt.le
    have hU : Set.Iio l = ⋃ n : ℕ, Set.Iic (l - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone (fun n : ℕ => Set.Iic (l - 1 / ((n : ℝ) + 1))) := by
      intro n k hnk
      have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact Set.Iic_subset_Iic.2 (by linarith)
    have hbound : μ (Set.Iio l) ≤ ENNReal.ofReal a := by
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun n => hle _ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal ha0.le hbound

lemma nvCost_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) {h p : ℝ}
    (hh : 0 ≤ h) (hp : 0 ≤ p) {l z : ℝ} (hlz : l ≤ z) :
    h * (z - l) * μ.real (Set.Iic l) ≤ mismatch μ h p z := by
  unfold mismatch
  have hI : Integrable (fun x => h * (z - l) * (Set.Iic l).indicator (1 : ℝ → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _
  calc h * (z - l) * μ.real (Set.Iic l)
      = ∫ x, h * (z - l) * (Set.Iic l).indicator (1 : ℝ → ℝ) x ∂μ := by
        rw [integral_const_mul, integral_indicator_one measurableSet_Iic]
    _ ≤ ∫ x, (h * max 0 (z - x) + p * max 0 (x - z)) ∂μ := by
        refine integral_mono hI (loss_integrable μ hint hh hp z) fun x => ?_
        by_cases hx : x ≤ l
        · rw [Set.indicator_of_mem (show x ∈ Set.Iic l from hx), Pi.one_apply, mul_one]
          have h1 : z - l ≤ max 0 (z - x) := le_max_of_le_right (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_nonneg hp (le_max_left 0 (x - z))]
        · rw [Set.indicator_of_notMem (show x ∉ Set.Iic l from hx), mul_zero]
          exact add_nonneg (mul_nonneg hh (le_max_left _ _)) (mul_nonneg hp (le_max_left _ _))

/-- Levels above the newsvendor target cost at least as much as the target. -/
lemma Cf_ge_target {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) {s : ℝ} (hs : nvTarget μ h p ≤ s) :
    Cf μ m h p w (nvTarget μ h p) ≤ Cf μ m h p w s := by
  obtain ⟨hz0, hzF, -⟩ := nvTarget_spec μ hμ hh hp
  have h1 := mismatch_sub_ge μ hint hh.le hp.le s (nvTarget μ h p) (Set.Iic (nvTarget μ h p))
    measurableSet_Iic (sub_ge_Iic hh.le hp.le s (nvTarget μ h p))
  have h2 : 0 ≤ (p + h) * μ.real (Set.Iic (nvTarget μ h p)) - p := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < p + h)).1 hzF
    linarith
  have h3 : Wf μ m (nvTarget μ h p) ≤ Wf μ m s :=
    (Wf_shape hμ hint m hm S).1 (Set.mem_Ici.2 hz0) (Set.mem_Ici.2 (hz0.trans hs)) hs
  unfold Cf
  have h4 : 0 ≤ (s - nvTarget μ h p) * ((h + p) * μ.real (Set.Iic (nvTarget μ h p)) - p) :=
    mul_nonneg (sub_nonneg.2 hs) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h3 hw]

/-- Levels below the left end of the search interval cost at least as much as the left end. -/
lemma Cf_ge_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ calibLow μ h p w) :
    Cf μ m h p w (calibLow μ h p w) ≤ Cf μ m h p w s := by
  obtain ⟨-, -, hlt⟩ := calibLow_spec μ hμ hh hp hw
  have h1 := mismatch_sub_ge μ hint hh.le hp.le s (calibLow μ h p w) (Set.Iio (calibLow μ h p w))
    measurableSet_Iio (sub_ge_Iio hh.le hp.le s (calibLow μ h p w))
  have h2 := Wf_slope hμ hint m hm S hs0 hs
  rw [← measureReal_def] at h2
  have h3 : (p + h + w) * μ.real (Set.Iio (calibLow μ h p w)) ≤ p := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < p + h + w)).1 hlt
    linarith
  obtain ⟨F, hF⟩ : ∃ F, F = μ.real (Set.Iio (calibLow μ h p w)) := ⟨_, rfl⟩
  rw [← hF] at h1 h2 h3
  unfold Cf
  have h4 : (calibLow μ h p w - s) * ((p + h + w) * F - p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

/-! ### Negative levels behave like level zero -/

lemma postOrder_self (m : ℕ) (x : ℕ → ℝ) (r : ℝ) (hr : r ≤ ∑ j ∈ Finset.range m, x j) :
    postOrder m x r = x := by
  funext k
  unfold postOrder
  split_ifs
  · rw [max_eq_left (by linarith), add_zero]
  · rfl

lemma preInv_le0 (m : ℕ) (d : ℕ → ℝ) (y : ℝ) (hy : y ≤ 0) :
    ∀ t, preInv m d (fun _ => y) t = preInv m d (fun _ => 0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs : 0 ≤ ∑ j ∈ Finset.range m, preInv m d (fun _ => 0) t j :=
      Finset.sum_nonneg fun j _ => preInv_nonneg m d _ t j
    simp only [preInv]
    rw [ih, postOrder_self m _ y (by linarith), postOrder_self m _ 0 hs]

lemma periodCost_le0 (m : ℕ) (h p w : ℝ) (d : ℕ → ℝ) (y : ℝ) (hy : y ≤ 0) (t : ℕ) :
    periodCost m h p w d (fun _ => y) t = periodCost m h p w d (fun _ => 0) t := by
  have hs : 0 ≤ ∑ j ∈ Finset.range m, preInv m d (fun _ => 0) t j :=
    Finset.sum_nonneg fun j _ => preInv_nonneg m d _ t j
  have hpost : postInv m d (fun _ => y) t = postInv m d (fun _ => 0) t := by
    unfold postInv
    rw [preInv_le0 m d y hy t, postOrder_self m _ _ (show y ≤ _ by linarith),
      postOrder_self m _ _ (show (0 : ℝ) ≤ _ from hs)]
  unfold periodCost stockAfterOrder expiry
  rw [hpost]

lemma avgCost_le0 {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ) (y : ℝ) (hy : y ≤ 0) :
    avgCost S m h p w (fun _ _ => y) = avgCost S m h p w (fun _ _ => 0) := by
  unfold avgCost
  simp only [periodCost_le0 m h p w _ y hy]

/-! ### The best single base stock -/

lemma menu_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (X : ℝ≥0∞) (δ : ℝ)
    (hX : ∀ s, 0 ≤ s → X ≤ ENNReal.ofReal (Cf μ m h p w s) + ENNReal.ofReal δ) :
    X ≤ menuCost μ m h p w 1 + ENNReal.ofReal δ := by
  unfold menuCost
  simp only [ENNReal.iInf_add]
  refine le_iInf fun S' => le_iInf fun T => le_iInf fun hT => le_iInf fun π => le_iInf fun hπ => ?_
  obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure S'.P
  have hy : ∀ t ω, π.y t ω = π.y 0 ω0 := fun t ω =>
    Finset.card_le_one.1 hT _ (hπ t ω) _ (hπ 0 ω0)
  have hπy : π.y = fun _ _ => π.y 0 ω0 := funext fun t => funext fun ω => hy t ω
  rw [hπy]
  by_cases hs0 : 0 ≤ π.y 0 ω0
  · rw [(Wf_spec hμ hint m hm hh hp hw S' _ hs0).2.2]
    exact hX _ hs0
  · rw [avgCost_le0 S' m h p w _ (le_of_lt (not_le.1 hs0)),
      (Wf_spec hμ hint m hm hh hp hw S' 0 le_rfl).2.2]
    exact hX 0 le_rfl

/-- Theorem 1 in the form used here: `C_1 + (r - 1) B ≤ r O`. -/
lemma thm1_conv {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    menuCost μ m h p w 1 +
        ENNReal.ofReal ((Real.exp 1 / (Real.exp 1 - 1) - 1) * nvCost μ h p) ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optCost μ m h p w := by
  have h1 := one_level_guarantee μ hμ hint m hm h p w hh hp hw
  have h2 := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw
  have hB0 : 0 ≤ nvCost μ h p := nvCost_nonneg μ hh.le hp.le
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have he1 : 0 < Real.exp 1 - 1 := by linarith
  have hr0 : 0 < Real.exp 1 / (Real.exp 1 - 1) := div_pos (by linarith) he1
  have hr1 : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) - 1 := by
    rw [sub_nonneg, le_div_iff₀ he1]
    linarith
  have hk : Real.exp 1 / (Real.exp 1 - 1) * (1 - Real.exp (-1)) = 1 := by
    rw [Real.exp_neg]
    field_simp
  by_cases hO : optCost μ m h p w = ⊤
  · rw [hO, ENNReal.mul_top (by simpa using hr0)]
    exact le_top
  have hC : menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p) ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p)) := by
    have := mul_le_mul_of_nonneg_left h1
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hr0.le, hk, ENNReal.ofReal_one, one_mul] at this
  have hC2 : menuCost μ m h p w 1 ≤ ENNReal.ofReal (nvCost μ h p) +
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p)) :=
    calc menuCost μ m h p w 1
        ≤ (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)) + ENNReal.ofReal (nvCost μ h p) :=
          le_tsub_add
      _ ≤ _ := by rw [add_comm]; exact add_le_add le_rfl hC
  calc menuCost μ m h p w 1 +
        ENNReal.ofReal ((Real.exp 1 / (Real.exp 1 - 1) - 1) * nvCost μ h p)
      ≤ (ENNReal.ofReal (nvCost μ h p) + ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
          (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p))) +
          ENNReal.ofReal ((Real.exp 1 / (Real.exp 1 - 1) - 1) * nvCost μ h p) :=
        add_le_add hC2 le_rfl
    _ = ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
          (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p)) +
          ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1) * nvCost μ h p) := by
        rw [add_comm (ENNReal.ofReal (nvCost μ h p)), add_assoc,
          ← ENNReal.ofReal_add hB0 (mul_nonneg hr1 hB0)]
        congr 2
        ring
    _ = ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optCost μ m h p w := by
        rw [ENNReal.ofReal_mul hr0.le, ← mul_add, tsub_add_cancel_of_le h2]

/-! ### Expected number of draws -/

lemma lint_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ)
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ)))
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (hq : μ (Set.Iio z) < 1) (n : ℕ) :
    ∫⁻ ω, ((calibState m h p w ℓ z η count (fun t => S.D t ω) n).2 : ℝ≥0∞) ∂S.P = 2 * n := by
  have hξ : Measurable (fun ω (t : ℕ) => S.D t ω) := measurable_pi_lambda _ fun t => demand_meas S t
  induction n with
  | zero => simp [state_zero]
  | succ k ih =>
    have hpos : Measurable (fun ω => ((calibState m h p w ℓ z η count (fun t => S.D t ω) k).2 :
        ℝ≥0∞)) :=
      measurable_from_nat.comp ((measurable_snd.comp (state_meas hmeas k)).comp hξ)
    have e : ∀ ω, ((calibState m h p w ℓ z η count (fun t => S.D t ω) (k + 1)).2 : ℝ≥0∞) =
        ((calibState m h p w ℓ z η count (fun t => S.D t ω) k).2 : ℝ≥0∞) + 1 +
          (Npil z (fun j => S.D (j + (calibState m h p w ℓ z η count
            (fun t => S.D t ω) k).2) ω) : ℝ≥0∞) := by
      intro ω
      rw [state_succ]
      push_cast
      rfl
    simp_rw [e]
    have hSM := strong_markov hμ S m h p w ℓ z η count hmeas hcausal hq k
      (fun x => (Npil z x.2 : ℝ≥0∞)) (measurable_from_nat.comp ((Npil_meas z).comp measurable_snd))
    simp only at hSM
    have hNm : Measurable (fun ω => (Npil z (fun j => S.D (j + (calibState m h p w ℓ z η count
        (fun t => S.D t ω) k).2) ω) : ℝ≥0∞)) :=
      measurable_from_nat.comp ((Npil_meas z).comp
        ((shiftN_meas (measurable_snd.comp (state_meas hmeas k))).comp hξ))
    rw [lintegral_add_right _ hNm, lintegral_add_right _ measurable_const, ih, hSM]
    simp only [lint_Npil S hq, lintegral_const, measure_univ, mul_one]
    push_cast
    ring

/-! ## Part 9: the SGD guarantee and Proposition 2 -/

lemma sgd_final {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν]
    (s : ℕ → Ω → ℝ) (c : ℕ → Ω → ℕ → ℝ) (hs : ∀ j, Measurable (s j))
    (hc : ∀ j, Measurable (c j)) {ℓ z u G : ℝ} (hlz : ℓ < z) (hu : ℓ ≤ u ∧ u ≤ z) (hG : 0 < G)
    (n : ℕ) (hn : 1 ≤ n) (hs0 : ∀ ω, s 0 ω = ℓ) (hsm : ∀ j ω, ℓ ≤ s j ω ∧ s j ω ≤ z)
    (Hf Kf : ℝ → (ℕ → ℝ) → ℝ) (hHf : Measurable (fun x : ℝ × (ℕ → ℝ) => Hf x.1 x.2))
    (hKu : Measurable (fun c' => Kf u c'))
    (hrec : ∀ j ω, s (j + 1) ω = max ℓ (min z (s j ω - (z - ℓ) / (G * Real.sqrt n) *
      Hf (s j ω) (c j ω))))
    (hSM : ∀ j (φ : ℝ × (ℕ → ℝ) → ℝ≥0∞), Measurable φ →
      ∫⁻ ω, φ (s j ω, c j ω) ∂P = ∫⁻ ω, ∫⁻ c', φ (s j ω, c') ∂ν ∂P)
    (hK0 : ∀ x c', 0 ≤ Kf x c') (hsub : ∀ x c', Kf x c' ≤ Hf x c' * (x - u) + Kf u c')
    (Cf : ℝ → ℝ)
    (hCf : ∀ x, ℓ ≤ x → x ≤ z → ∫⁻ c', ENNReal.ofReal (Kf x c') ∂ν = ENNReal.ofReal (Cf x))
    (hCf0 : 0 ≤ Cf u)
    (hG2 : ∀ x, ∫⁻ c', ENNReal.ofReal (Hf x c' ^ 2) ∂ν ≤ ENNReal.ofReal (G ^ 2)) :
    ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ j ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (Cf (s j ω)) ∂P ≤
      ENNReal.ofReal (Cf u + (z - ℓ) * G / Real.sqrt n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hD : 0 < z - ℓ := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = (z - ℓ) / (G * Real.sqrt n) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  rw [← hη] at hrec
  have hstep := fun j => sgd_step P ν s c hs hc hηpos hu hsm Hf Kf hHf hKu hrec hSM hK0 hsub Cf
    hCf (G ^ 2) hG2 j
  have hsum := sgd_sum P (fun j => ∫⁻ ω, ENNReal.ofReal ((s j ω - u) ^ 2) ∂P)
    (fun j => ∫⁻ ω, ENNReal.ofReal (Cf (s j ω)) ∂P) (ENNReal.ofReal (2 * η))
    (ENNReal.ofReal (η ^ 2 * G ^ 2) + ENNReal.ofReal (2 * η) * ENNReal.ofReal (Cf u)) hstep n
  have he0 : ∫⁻ ω, ENNReal.ofReal ((s 0 ω - u) ^ 2) ∂P ≤ ENNReal.ofReal ((z - ℓ) ^ 2) := by
    simp only [hs0, lintegral_const, measure_univ, mul_one]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hu.1, hu.2]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ j ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (Cf (s j ω)) ∂P :=
    ⟨_, rfl⟩
  rw [← hX] at hsum ⊢
  have hR : ENNReal.ofReal ((z - ℓ) ^ 2) + (n : ℝ≥0∞) * (ENNReal.ofReal (η ^ 2 * G ^ 2) +
      ENNReal.ofReal (2 * η) * ENNReal.ofReal (Cf u)) =
      ENNReal.ofReal ((z - ℓ) ^ 2 + n * (η ^ 2 * G ^ 2 + 2 * η * Cf u)) := by
    have h1 : 0 ≤ η ^ 2 * G ^ 2 := by positivity
    have h2 : 0 ≤ 2 * η * Cf u := mul_nonneg (by linarith) hCf0
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg h1 h2))]
  have hmain : ENNReal.ofReal (2 * η) * X ≤
      ENNReal.ofReal ((z - ℓ) ^ 2 + n * (η ^ 2 * G ^ 2 + 2 * η * Cf u)) := by
    rw [← hR]
    calc ENNReal.ofReal (2 * η) * X
        ≤ ∫⁻ ω, ENNReal.ofReal ((s n ω - u) ^ 2) ∂P + ENNReal.ofReal (2 * η) * X := le_add_self
      _ ≤ _ := hsum
      _ ≤ _ := add_le_add he0 le_rfl
  have hX2 : X ≤ ENNReal.ofReal (1 / (2 * η)) *
      ENNReal.ofReal ((z - ℓ) ^ 2 + n * (η ^ 2 * G ^ 2 + 2 * η * Cf u)) := by
    have := mul_le_mul_of_nonneg_left hmain (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / (2 * η)))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show 1 / (2 * η) * (2 * η) = 1 by field_simp, ENNReal.ofReal_one, one_mul] at this
  calc ENNReal.ofReal ((n : ℝ)⁻¹) * X
      ≤ ENNReal.ofReal ((n : ℝ)⁻¹) * (ENNReal.ofReal (1 / (2 * η)) *
          ENNReal.ofReal ((z - ℓ) ^ 2 + n * (η ^ 2 * G ^ 2 + 2 * η * Cf u))) :=
        mul_le_mul_of_nonneg_left hX2 zero_le
    _ = ENNReal.ofReal ((n : ℝ)⁻¹ * (1 / (2 * η)) *
          ((z - ℓ) ^ 2 + n * (η ^ 2 * G ^ 2 + 2 * η * Cf u))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (Cf u + (z - ℓ) * G / Real.sqrt n) := by
        congr 1
        obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt n := ⟨_, rfl⟩
        have hn2 : (n : ℝ) = t ^ 2 := by rw [ht]; exact (Real.sq_sqrt hnpos.le).symm
        have htpos : 0 < t := by rw [ht]; exact hsq
        rw [hη, ← ht, hn2]
        field_simp
        ring

/-- Proposition 2, with the step count `count` computed from the cycle's own demands. -/
theorem prop2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ)
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s)
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ)))
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (S : DemandEnv μ) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => calibratedStock μ m h p w count (fun i => S.D i ω)) ∂S.P
        ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optCost μ m h p w ∧
      ∫⁻ ω, (calibDraws μ m h p w count (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
        ≤ 2 * (calibIterations m h p w : ℝ≥0∞) := by
  obtain ⟨hz0, hzF, hzlt⟩ := nvTarget_spec μ hμ hh hp
  obtain ⟨hl0, hlF, -⟩ := calibLow_spec μ hμ hh hp hw
  have hph : 0 < p + h := by linarith
  have hq : μ (Set.Iio (nvTarget μ h p)) < 1 := by
    have h1 : μ.real (Set.Iio (nvTarget μ h p)) < 1 :=
      lt_of_le_of_lt hzlt ((div_lt_one hph).2 (by linarith))
    rw [measureReal_def] at h1
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).1 (by simpa using h1)
  have hξ : Measurable (fun ω (t : ℕ) => S.D t ω) := measurable_pi_lambda _ fun t => demand_meas S t
  have hthm1 := thm1_conv hμ hint m hm hh hp hw
  refine ⟨?_, ?_⟩
  · unfold calibratedStock
    by_cases hzl : nvTarget μ h p ≤ calibLow μ h p w
    · simp only [if_pos hzl]
      rw [lintegral_const, measure_univ, mul_one, (Wf_spec hμ hint m hm hh hp hw S _ hz0).2.2]
      have hmen := menu_bound hμ hint m hm hh hp hw
        (ENNReal.ofReal (Cf μ m h p w (nvTarget μ h p))) 0 (fun s hs => by
          rw [ENNReal.ofReal_zero, add_zero]
          apply ENNReal.ofReal_le_ofReal
          rcases le_total (nvTarget μ h p) s with hzs | hsz
          · exact Cf_ge_target hμ hint m hm hh hp hw S hzs
          · have h1 := Cf_ge_low hμ hint m hm hh hp hw S hs (hsz.trans hzl)
            have h2 := Cf_ge_target hμ hint m hm hh hp hw S hzl
            linarith)
      rw [ENNReal.ofReal_zero, add_zero] at hmen
      exact hmen.trans (le_self_add.trans hthm1)
    · simp only [if_neg hzl]
      have hlz : calibLow μ h p w < nvTarget μ h p := not_le.1 hzl
      obtain ⟨n, hn⟩ : ∃ n, n = calibIterations m h p w := ⟨_, rfl⟩
      obtain ⟨G, hG⟩ : ∃ G, G = calibG m h p w := ⟨_, rfl⟩
      rw [← hn, ← hG]
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hK0 : 0 < max h p + w / m :=
        add_pos_of_pos_of_nonneg (lt_max_of_lt_left hh) (by positivity)
      have hq0 : 0 < h / (p + h) := div_pos hh hph
      have hGpos : 0 < G := by
        rw [hG]
        unfold calibG
        exact mul_pos (Real.sqrt_pos.2 (div_pos two_pos hq0)) hK0
      have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
      have he1 : 0 < Real.exp 1 - 1 := by linarith
      have hr1 : 0 < Real.exp 1 / (Real.exp 1 - 1) - 1 := by
        rw [sub_pos, lt_div_iff₀ he1]
        linarith
      have ha0 : 0 < p / (p + h + w) := div_pos hp (by linarith)
      have hden : 0 < h * (p / (p + h + w)) * (Real.exp 1 / (Real.exp 1 - 1) - 1) := by positivity
      have hn1 : 1 ≤ n := by
        rw [hn]
        unfold calibIterations
        rw [← hG]
        exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      -- second moment bound
      have hqge : ENNReal.ofReal (h / (p + h)) ≤ μ (Set.Ici (nvTarget μ h p)) := by
        rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def,
          ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
        have : 1 - p / (p + h) = h / (p + h) := by field_simp; ring
        linarith
      have hG2 : ∀ x, ∫⁻ c, ENNReal.ofReal (Hpil m h p w (nvTarget μ h p) count x c ^ 2)
          ∂(Measure.infinitePi fun _ : ℕ => μ) ≤ ENNReal.ofReal (G ^ 2) := by
        intro x
        refine (lint_Hpil_sq S m hm hh.le hp.le hw hcount hq x).trans ?_
        have hinv : (μ (Set.Ici (nvTarget μ h p)))⁻¹ ≤ ENNReal.ofReal ((h / (p + h))⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos hq0]
          exact ENNReal.inv_le_inv.2 hqge
        calc 2 * ENNReal.ofReal ((max h p + w / m) ^ 2) * (μ (Set.Ici (nvTarget μ h p)))⁻¹
            ≤ 2 * ENNReal.ofReal ((max h p + w / m) ^ 2) * ENNReal.ofReal ((h / (p + h))⁻¹) := by
              gcongr
          _ = ENNReal.ofReal (G ^ 2) := by
              rw [hG]
              unfold calibG
              rw [mul_pow, Real.sq_sqrt (div_pos two_pos hq0).le, ← ENNReal.ofReal_ofNat 2,
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp
      -- the iterates
      have hs : ∀ j, Measurable (fun ω => (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
          ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
          (fun t => S.D t ω) j).1) := fun j => (measurable_fst.comp (state_meas hmeas j)).comp hξ
      have hc : ∀ j, Measurable (fun ω (k : ℕ) => S.D (k + (calibState m h p w (calibLow μ h p w)
          (nvTarget μ h p) ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
          (fun t => S.D t ω) j).2) ω) := fun j =>
        (shiftN_meas (measurable_snd.comp (state_meas hmeas j))).comp hξ
      have hsm := fun j ω => state_mem m h p w (calibLow μ h p w) (nvTarget μ h p)
        ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count (fun t => S.D t ω) j hlz.le
      -- the bound for every comparison level
      have hbound : ∀ u, calibLow μ h p w ≤ u → u ≤ nvTarget μ h p →
          ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ j ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (Cf μ m h p w
            (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
              ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
              (fun t => S.D t ω) j).1) ∂S.P ≤
          ENNReal.ofReal (Cf μ m h p w u +
            (nvTarget μ h p - calibLow μ h p w) * G / Real.sqrt n) := by
        intro u hu1 hu2
        exact sgd_final S.P (Measure.infinitePi fun _ : ℕ => μ) _ _ hs hc hlz ⟨hu1, hu2⟩ hGpos n
          hn1 (fun ω => by simp only [state_zero]) hsm (Hpil m h p w (nvTarget μ h p) count)
          (fun x c => Ipil (nvTarget μ h p) c * Kcy m h p w (nvTarget μ h p) x
            (fun i => c (i + 1))) (Hpil_meas hmeas)
          ((Ipil_meas _).mul ((Kcy_meas hm h p w _ u).comp shift1_meas))
          (fun j ω => by simp only [state_succ])
          (fun j φ hφ => strong_markov hμ S m h p w _ _ _ count hmeas hcausal hq j φ hφ)
          (fun x c => mul_nonneg (by unfold Ipil; split_ifs <;> norm_num)
            (Kcy_nonneg hm hh.le hp.le hw x _))
          (fun x c => Hpil_sub_ge hm hh.le hp.le hw hcount x u c) (Cf μ m h p w)
          (fun x hx1 hx2 => cycle_cost hμ hint S m hm hh.le hp.le hw (hl0.trans hx1) hx2 hq
            (Wf μ m x) (Wf_spec hμ hint m hm hh hp hw S x (hl0.trans hx1)).1)
          (Cf_nonneg hμ hint m hm hh.le hp.le hw S u (hl0.trans hu1)) hG2
      -- the returned level and Jensen
      have hsj0 : ∀ j ω, 0 ≤ (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
          ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
          (fun t => S.D t ω) j).1 := fun j ω => hl0.trans (hsm j ω).1
      have havg : ∀ ω, calibLow μ h p w ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
            ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
            (fun i => S.D i ω) j).1 := by
        intro ω
        have h1 : ∑ j ∈ Finset.range n, calibLow μ h p w ≤ ∑ j ∈ Finset.range n,
            (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
              ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
              (fun i => S.D i ω) j).1 := Finset.sum_le_sum fun j _ => (hsm j ω).1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        rw [le_inv_mul_iff₀ hnpos]
        linarith
      have hconv := Cf_convex hμ hint m hm hh.le hp.le hw S
      have hjensen : ∀ ω, Cf μ m h p w ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
            ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
            (fun i => S.D i ω) j).1) ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Cf μ m h p w
          (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
            ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
            (fun i => S.D i ω) j).1 := by
        intro ω
        have := hconv.map_sum_le (t := Finset.range n) (w := fun _ => (n : ℝ)⁻¹)
          (p := fun j => (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
            ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
            (fun i => S.D i ω) j).1)
          (fun _ _ => inv_nonneg.2 hnpos.le)
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hnpos.ne'])
          (fun j _ => Set.mem_Ici.2 (hsj0 j ω))
        simp only [smul_eq_mul] at this
        rw [Finset.mul_sum, Finset.mul_sum]
        exact this
      have hcont := Cf_clamp_cont hμ hint m hm hh.le hp.le hw S
      have hmeasC : ∀ j, Measurable (fun ω => ENNReal.ofReal (Cf μ m h p w
          (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
            ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
            (fun i => S.D i ω) j).1)) := by
        intro j
        have e : (fun ω => ENNReal.ofReal (Cf μ m h p w
            (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
              ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
              (fun i => S.D i ω) j).1)) = fun ω => ENNReal.ofReal (Cf μ m h p w (max 0
            (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
              ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
              (fun i => S.D i ω) j).1)) := by
          funext ω
          rw [max_eq_right (hsj0 j ω)]
        rw [e]
        exact (hcont.measurable.comp (hs j)).ennreal_ofReal
      -- the expected cost of the returned level
      have hX : ∀ u, calibLow μ h p w ≤ u → u ≤ nvTarget μ h p →
          ∫⁻ ω, avgCost S m h p w (fun _ _ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
            (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
              ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
              (fun i => S.D i ω) j).1) ∂S.P ≤
          ENNReal.ofReal (Cf μ m h p w u +
            (nvTarget μ h p - calibLow μ h p w) * G / Real.sqrt n) := by
        intro u hu1 hu2
        refine le_trans ?_ (hbound u hu1 hu2)
        calc ∫⁻ ω, avgCost S m h p w (fun _ _ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
              (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
                ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
                (fun i => S.D i ω) j).1) ∂S.P
            ≤ ∫⁻ ω, ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ j ∈ Finset.range n, ENNReal.ofReal
                (Cf μ m h p w (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
                  ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
                  (fun i => S.D i ω) j).1) ∂S.P := by
              refine lintegral_mono fun ω => ?_
              rw [(Wf_spec hμ hint m hm hh hp hw S _ (hl0.trans (havg ω))).2.2,
                ← ENNReal.ofReal_sum_of_nonneg (fun j _ => Cf_nonneg hμ hint m hm hh.le hp.le hw S
                  _ (hsj0 j ω)), ← ENNReal.ofReal_mul (inv_nonneg.2 hnpos.le)]
              exact ENNReal.ofReal_le_ofReal (hjensen ω)
          _ = ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ j ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal
                (Cf μ m h p w (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
                  ((nvTarget μ h p - calibLow μ h p w) / (G * Real.sqrt n)) count
                  (fun i => S.D i ω) j).1) ∂S.P := by
              rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hmeasC j),
                lintegral_finset_sum _ fun j _ => hmeasC j]
      -- the slack is at most (r - 1) B
      have hδ : (nvTarget μ h p - calibLow μ h p w) * G / Real.sqrt n ≤
          (Real.exp 1 / (Real.exp 1 - 1) - 1) * nvCost μ h p := by
        have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
        have hsqrt : G / (h * (p / (p + h + w)) * (Real.exp 1 / (Real.exp 1 - 1) - 1)) ≤
            Real.sqrt n := by
          rw [hn]
          unfold calibIterations
          rw [← hG]
          calc G / (h * (p / (p + h + w)) * (Real.exp 1 / (Real.exp 1 - 1) - 1))
              = Real.sqrt ((G / (h * (p / (p + h + w)) *
                  (Real.exp 1 / (Real.exp 1 - 1) - 1))) ^ 2) :=
                (Real.sqrt_sq (by positivity)).symm
            _ ≤ _ := Real.sqrt_le_sqrt (Nat.le_ceil _)
        have hGn : G / Real.sqrt n ≤ h * (p / (p + h + w)) * (Real.exp 1 / (Real.exp 1 - 1) - 1) := by
          rw [div_le_iff₀ hsq]
          rw [div_le_iff₀ hden] at hsqrt
          linarith
        have hB := nvCost_ge μ hint hh.le hp.le hlz.le
        have hBn : nvCost μ h p = mismatch μ h p (nvTarget μ h p) := rfl
        rw [← hBn] at hB
        have hD : 0 ≤ nvTarget μ h p - calibLow μ h p w := by linarith
        rw [mul_div_assoc]
        calc (nvTarget μ h p - calibLow μ h p w) * (G / Real.sqrt n)
            ≤ (nvTarget μ h p - calibLow μ h p w) *
                (h * (p / (p + h + w)) * (Real.exp 1 / (Real.exp 1 - 1) - 1)) :=
              mul_le_mul_of_nonneg_left hGn hD
          _ ≤ (Real.exp 1 / (Real.exp 1 - 1) - 1) *
                (h * (nvTarget μ h p - calibLow μ h p w) * μ.real (Set.Iic (calibLow μ h p w))) := by
              have := mul_le_mul_of_nonneg_left hlF
                (mul_nonneg (mul_nonneg hh.le hD) hr1.le)
              nlinarith [this]
          _ ≤ (Real.exp 1 / (Real.exp 1 - 1) - 1) * nvCost μ h p :=
              mul_le_mul_of_nonneg_left hB hr1.le
      -- compare with the best base stock and apply Theorem 1
      have hmen := menu_bound hμ hint m hm hh hp hw _
        ((nvTarget μ h p - calibLow μ h p w) * G / Real.sqrt n) (fun s hs => by
          obtain ⟨u, hu⟩ : ∃ u, u = max (calibLow μ h p w) (min (nvTarget μ h p) s) := ⟨_, rfl⟩
          have hu1 : calibLow μ h p w ≤ u := by rw [hu]; exact le_max_left _ _
          have hu2 : u ≤ nvTarget μ h p := by rw [hu]; exact max_le hlz.le (min_le_left _ _)
          have hCu : Cf μ m h p w u ≤ Cf μ m h p w s := by
            rcases le_total s (calibLow μ h p w) with hsl | hls
            · have : u = calibLow μ h p w := by
                rw [hu]
                exact max_eq_left ((min_le_right _ _).trans hsl)
              rw [this]
              exact Cf_ge_low hμ hint m hm hh hp hw S hs hsl
            · rcases le_total s (nvTarget μ h p) with hsz | hzs
              · have : u = s := by rw [hu, min_eq_right hsz, max_eq_right hls]
                rw [this]
              · have : u = nvTarget μ h p := by rw [hu, min_eq_left hzs, max_eq_right hlz.le]
                rw [this]
                exact Cf_ge_target hμ hint m hm hh hp hw S hzs
          have hδ0 : 0 ≤ (nvTarget μ h p - calibLow μ h p w) * G / Real.sqrt n := by
            have : 0 ≤ nvTarget μ h p - calibLow μ h p w := by linarith
            positivity
          refine (hX u hu1 hu2).trans ?_
          rw [← ENNReal.ofReal_add (Cf_nonneg hμ hint m hm hh.le hp.le hw S s hs) hδ0]
          exact ENNReal.ofReal_le_ofReal (by linarith))
      exact hmen.trans ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal hδ)).trans hthm1)
  · unfold calibDraws
    by_cases hzl : nvTarget μ h p ≤ calibLow μ h p w
    · simp only [if_pos hzl, Nat.cast_zero, lintegral_zero]
      exact zero_le
    · simp only [if_neg hzl]
      rw [lint_pos hμ S m h p w _ _ _ count hmeas hcausal hq]

end CalAux

open CalAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ)
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s)
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ)))
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (S : DemandEnv μ) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => calibratedStock μ m h p w count (fun i => S.D i ω)) ∂S.P
        ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optCost μ m h p w ∧
      ∫⁻ ω, (calibDraws μ m h p w count (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
        ≤ 2 * (calibIterations m h p w : ℝ≥0∞) :=
  prop2 μ hμ hint m hm h p w hh hp hw count hcount hmeas hcausal S
