-- Prove2me | solution 1 for PerishableInventory.expiry_at_fixed_level
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T04:06:58.270798+00:00
-- url     : https://prove2.me/submissions/af6b4d9d-5b7b-40e0-a7f0-8c2b16a98f91

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Mathlib.Probability.Independence.Integration
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace ExpiryFixedAux

/-! ### Packing values -/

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

/-! ### Backward gains of a block -/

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

/-! ### FIFO bookkeeping -/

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

/-! ### Stationary policies -/

lemma x_nonneg {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (ω : π.Ω) :
    ∀ t k, 0 ≤ π.x t ω k := by
  have hrec : ∀ t, π.x t ω =
      ageStock m (postOrder m (π.x (t - 1) ω) (π.y (t - 1) ω)) (π.D (t - 1) ω) := by
    intro t
    have e := π.dyn (t - 1) ω
    rw [sub_add_cancel] at e
    exact e
  suffices H : ∀ j k, m ≤ k + 1 + j → ∀ t, 0 ≤ π.x t ω k from
    fun t k => H m k (by omega) t
  intro j
  induction j with
  | zero =>
    intro k hk t
    have h0 : π.x t ω k = 0 := by
      rw [hrec t]
      simp only [ageStock]
      exact if_neg (by omega)
    exact le_of_eq h0.symm
  | succ j ih =>
    intro k hk t
    by_cases hkm : k + 1 < m
    · rw [hrec t, ageStock_of_lt _ _ hkm]
      refine le_min ?_ (le_max_left _ _)
      have h1 := ih (k + 1) (by omega) (t - 1)
      by_cases hk1 : k + 1 = m - 1
      · simp only [postOrder, if_pos hk1]
        exact add_nonneg h1 (le_max_left _ _)
      · simp only [postOrder, if_neg hk1]
        exact h1
    · exact ih k (by omega) t

lemma expiryAt_nonneg {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (ω : π.Ω) (t : ℤ) :
    0 ≤ π.expiryAt t ω :=
  leftover_nonneg (postOrder_nonneg (x_nonneg π ω t) _) _ _

lemma expiry_le_stock {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (π : StationaryPolicy μ m)
    (ω : π.Ω) (t : ℤ) : π.expiryAt t ω ≤ π.stock t ω := by
  have hv : ∀ k, 0 ≤ postOrder m (π.x t ω) (π.y t ω) k := postOrder_nonneg (x_nonneg π ω t) _
  calc π.expiryAt t ω ≤ postOrder m (π.x t ω) (π.y t ω) 0 := by
        unfold StationaryPolicy.expiryAt leftover
        exact min_le_left _ _
    _ ≤ ∑ k ∈ Finset.range m, postOrder m (π.x t ω) (π.y t ω) k :=
        Finset.single_le_sum (fun k _ => hv k) (Finset.mem_range.2 (by omega))
    _ = π.stock t ω := rfl

lemma window_expiry {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (ω : π.Ω)
    (hD : ∀ t, 0 ≤ π.D t ω) (t : ℤ) :
    π.stock t ω - ∑ j ∈ Finset.range m, π.D (t + j) ω ≤
      ∑ j ∈ Finset.range m, π.expiryAt (t + j) ω := by
  have h := window_core m (fun i => π.x (t + i) ω) (fun i => π.y (t + i) ω)
    (fun i => π.D (t + i) ω) (fun i k => x_nonneg π ω _ k) (fun i => hD _) (fun i => by
      show π.x (t + ((i + 1 : ℕ) : ℤ)) ω = _
      have e : t + ((i + 1 : ℕ) : ℤ) = (t + (i : ℤ)) + 1 := by push_cast; ring
      rw [e]
      exact π.dyn _ ω)
  simp only [Nat.cast_zero, add_zero] at h
  exact h

/-- On every path with nonnegative demand, expiry over a block pays for the gains on dates
with stock at least s. -/
lemma pathwise {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (π : StationaryPolicy μ m) (ω : π.Ω)
    (hD : ∀ t, 0 ≤ π.D t ω) (s : ℝ) (L : ℕ) :
    ∑ t ∈ Finset.range L, ind s (π.stock t ω) * gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t ≤
      ∑ t ∈ Finset.range L, π.expiryAt t ω := by
  have h := greedy m L hm (fun k : ℕ => π.D (k : ℤ) ω) s (fun t => π.stock t ω)
    (fun t => π.expiryAt t ω) (fun t => expiryAt_nonneg π ω t) (fun t _ => by
      have := window_expiry π ω hD t
      simp only [Nat.cast_add]
      exact this) 0
  rw [← Finset.range_eq_Ico] at h
  exact h

/-! ### Measurability and stationarity -/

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

lemma meas_D {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable (π.D t) :=
  (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl

lemma meas_x {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable (π.x t) :=
  (π.meas_x t).mono (π.𝓕.le t) le_rfl

lemma meas_y {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable (π.y t) :=
  (π.meas_y t).mono (π.𝓕.le t) le_rfl

lemma meas_stock_F {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable[π.𝓕 t] (π.stock t) := by
  have hx : ∀ j, Measurable[π.𝓕 t] (fun ω => π.x t ω j) :=
    fun j => (measurable_pi_apply j).comp (π.meas_x t)
  show Measurable[π.𝓕 t] (fun ω => ∑ k ∈ Finset.range m, postOrder m (π.x t ω) (π.y t ω) k)
  exact Finset.measurable_sum (Finset.range m) fun k _ => meas_postOrder m hx (π.meas_y t) k

lemma meas_stock {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable (π.stock t) :=
  (meas_stock_F π t).mono (π.𝓕.le t) le_rfl

lemma D_ae_nonneg {μ : Measure ℝ} {m : ℕ} (hμ : μ (Set.Iio 0) = 0) (π : StationaryPolicy μ m) :
    ∀ᵐ ω ∂π.P, ∀ t, 0 ≤ π.D t ω := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have e : {ω | ¬ 0 ≤ π.D t ω} = π.D t ⁻¹' Set.Iio 0 := by
    ext ω
    simp
  rw [e, ← Measure.map_apply (meas_D π t) measurableSet_Iio, π.law t, hμ]

lemma D_integrable {μ : Measure ℝ} {m : ℕ} (hint : Integrable id μ) (π : StationaryPolicy μ m)
    (t : ℤ) : Integrable (π.D t) π.P := by
  have h1 : Integrable id (π.P.map (π.D t)) := by rw [π.law t]; exact hint
  exact h1.comp_measurable (meas_D π t)

lemma meas_path {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (k : ℤ) :
    Measurable (fun ω (t' : ℤ) => (π.x (t' + k) ω, π.y (t' + k) ω, π.D (t' + k) ω)) :=
  measurable_pi_lambda _ fun t' =>
    (meas_x π (t' + k)).prodMk ((meas_y π (t' + k)).prodMk (meas_D π (t' + k)))

lemma meas_path0 {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    Measurable (fun ω (t' : ℤ) => (π.x t' ω, π.y t' ω, π.D t' ω)) :=
  measurable_pi_lambda _ fun t' => (meas_x π t').prodMk ((meas_y π t').prodMk (meas_D π t'))

lemma stat_measure {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m)
    (A : Set ((ℕ → ℝ) × ℝ × ℝ)) (hA : MeasurableSet A) (t : ℤ) :
    π.P {ω | (π.x t ω, π.y t ω, π.D t ω) ∈ A} = π.P {ω | (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∈ A} := by
  have hS : MeasurableSet {f : ℤ → (ℕ → ℝ) × ℝ × ℝ | f 0 ∈ A} := measurable_pi_apply 0 hA
  have e1 : {ω | (π.x t ω, π.y t ω, π.D t ω) ∈ A} =
      (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω)) ⁻¹'
        {f : ℤ → (ℕ → ℝ) × ℝ × ℝ | f 0 ∈ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, zero_add]
  have e0 : {ω | (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∈ A} =
      (fun ω (t' : ℤ) => (π.x t' ω, π.y t' ω, π.D t' ω)) ⁻¹'
        {f : ℤ → (ℕ → ℝ) × ℝ × ℝ | f 0 ∈ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
  rw [e1, e0, ← Measure.map_apply (meas_path π t) hS, ← Measure.map_apply (meas_path0 π) hS,
    π.stationary t]

lemma stat_integral {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m)
    (F : (ℕ → ℝ) × ℝ × ℝ → ℝ) (hF : Measurable F) (t : ℤ) :
    ∫ ω, F (π.x t ω, π.y t ω, π.D t ω) ∂π.P = ∫ ω, F (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∂π.P := by
  have hG : Measurable (fun f : ℤ → (ℕ → ℝ) × ℝ × ℝ => F (f 0)) :=
    hF.comp (measurable_pi_apply 0)
  have h1 : ∫ ω, F (π.x t ω, π.y t ω, π.D t ω) ∂π.P =
      ∫ f, F (f 0) ∂(π.P.map
        (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω))) := by
    rw [integral_map (meas_path π t).aemeasurable hG.aestronglyMeasurable]
    simp only [zero_add]
  have h0 : ∫ ω, F (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∂π.P =
      ∫ f, F (f 0) ∂(π.P.map (fun ω (t' : ℤ) => (π.x t' ω, π.y t' ω, π.D t' ω))) := by
    rw [integral_map (meas_path0 π).aemeasurable hG.aestronglyMeasurable]
  rw [h1, h0, π.stationary t]

/-! ### Independence of future demand -/

/-- A variable known at period i, followed by the demands of periods i, i + 1, …. -/
noncomputable def augSeq {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (i : ℤ)
    (Y : π.Ω → ℝ) : ℕ → π.Ω → ℝ
  | 0 => Y
  | k + 1 => π.D (i + k)

lemma augSeq_iIndep {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (i : ℤ) (Y : π.Ω → ℝ)
    (hY : Measurable[π.𝓕 i] Y) : iIndepFun (augSeq π i Y) π.P := by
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
      have hB : MeasurableSet[π.𝓕 (i + k)] (⋂ j ∈ s, augSeq π i Y j ⁻¹' sets j) := by
        refine Finset.measurableSet_biInter s fun j hj => ?_
        have hj' := hlt j hj
        have hmj : Measurable[π.𝓕 (i + k)] (augSeq π i Y j) := by
          cases j with
          | zero => exact hY.mono (π.𝓕.mono (by omega)) le_rfl
          | succ l => exact (π.meas_D (i + l)).mono (π.𝓕.mono (by omega)) le_rfl
        exact hmj (hsets j (Finset.mem_insert_of_mem hj))
      have hA : MeasurableSet[MeasurableSpace.comap (π.D (i + k)) inferInstance]
          (augSeq π i Y (k + 1) ⁻¹' sets (k + 1)) :=
        MeasurableSpace.measurableSet_comap.2
          ⟨sets (k + 1), hsets (k + 1) (Finset.mem_insert_self _ s), rfl⟩
      rw [(Indep_iff _ _ _).1 (π.indep (i + k)) _ _ hA hB,
        ih (fun j hj => hsets j (Finset.mem_insert_of_mem hj))]

/-- A function of a variable known at period i is independent of anything determined by the
demands of periods i, i + 1, …. -/
lemma indep_future {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (i : ℤ) (Y : π.Ω → ℝ)
    (hY : Measurable[π.𝓕 i] Y) {f : ℝ → ℝ} (hf : Measurable f) {G : π.Ω → ℝ}
    (hG : ∀ M : MeasurableSpace π.Ω, (∀ j : ℕ, Measurable[M] (π.D (i + j))) → Measurable[M] G) :
    IndepFun (fun ω => f (Y ω)) G π.P := by
  have hAm : ∀ k, Measurable (augSeq π i Y k) := by
    intro k
    cases k with
    | zero => exact hY.mono (π.𝓕.le _) le_rfl
    | succ l => exact meas_D π _
  have hind := indep_iSup_of_disjoint (fun k => (hAm k).comap_le) (augSeq_iIndep π i Y hY).iIndep
    (S := ({0} : Set ℕ)) (T := {k : ℕ | 1 ≤ k}) (Set.disjoint_left.2 fun a ha hb => by
      rw [Set.mem_singleton_iff] at ha
      rw [Set.mem_setOf_eq] at hb
      omega)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
  · have hle : MeasurableSpace.comap (augSeq π i Y 0) inferInstance ≤
        ⨆ k ∈ ({0} : Set ℕ), MeasurableSpace.comap (augSeq π i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ ({0} : Set ℕ)) =>
        MeasurableSpace.comap (augSeq π i Y k) inferInstance) 0 rfl
    refine le_trans ?_ hle
    exact (hf.comp (comap_measurable (augSeq π i Y 0))).comap_le
  · apply Measurable.comap_le
    apply hG
    intro j
    have hle : MeasurableSpace.comap (augSeq π i Y (j + 1)) inferInstance ≤
        ⨆ k ∈ {k : ℕ | 1 ≤ k}, MeasurableSpace.comap (augSeq π i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | 1 ≤ k}) =>
        MeasurableSpace.comap (augSeq π i Y k) inferInstance) (j + 1) (by simp)
    exact (comap_measurable (augSeq π i Y (j + 1))).mono hle le_rfl

lemma gain_integrable {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (hint : Integrable id μ)
    (π : StationaryPolicy μ m) (L : ℕ) (s : ℝ) (t : ℕ) :
    Integrable (fun ω => gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t) π.P := by
  have hD : ∀ k, Measurable (fun ω => rev L (fun k : ℕ => π.D (k : ℤ) ω) k) :=
    fun k => meas_D π ((L - 1 - k : ℕ) : ℤ)
  have hDi : ∀ k, Integrable (fun ω => rev L (fun k : ℕ => π.D (k : ℤ) ω) k) π.P :=
    fun k => D_integrable hint π ((L - 1 - k : ℕ) : ℤ)
  exact (pack_integrable hm (fun k ω => rev L (fun k : ℕ => π.D (k : ℤ) ω) k) hD hDi s
    (L - t)).sub (pack_integrable hm (fun k ω => rev L (fun k : ℕ => π.D (k : ℤ) ω) k) hD hDi s
      (L - (t + 1)))

lemma indep_gain {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (hint : Integrable id μ)
    (π : StationaryPolicy μ m) (L : ℕ) (s : ℝ) (t : ℕ) :
    ∫ ω, ind s (π.stock t ω) * gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t ∂π.P =
      (π.P {ω | s ≤ π.stock t ω}).toReal *
        ∫ ω, gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t ∂π.P := by
  have hG : ∀ M : MeasurableSpace π.Ω, (∀ j : ℕ, Measurable[M] (π.D ((t : ℤ) + j))) →
      Measurable[M] (fun ω => gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t) := by
    intro M hM
    have e : (fun ω => gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t) = fun ω =>
        packing m (L - t) (fun k => π.D ((t + (L - 1 - t - k) : ℕ) : ℤ) ω) (fun _ => s) -
          packing m (L - (t + 1)) (fun k => π.D ((t + (L - 1 - t - k) : ℕ) : ℤ) ω)
            (fun _ => s) := by
      funext ω
      exact gain_future m L _ s t
    have hM' : ∀ k, Measurable[M] (fun ω => π.D ((t + (L - 1 - t - k) : ℕ) : ℤ) ω) := by
      intro k
      have h1 := hM (L - 1 - t - k)
      rw [Nat.cast_add]
      exact h1
    rw [e]
    exact (pack_meas hm (fun k ω => π.D ((t + (L - 1 - t - k) : ℕ) : ℤ) ω) hM' s (L - t)).sub
      (pack_meas hm (fun k ω => π.D ((t + (L - 1 - t - k) : ℕ) : ℤ) ω) hM' s (L - (t + 1)))
  have hXR := indep_future π (t : ℤ) (π.stock t) (meas_stock_F π t) (measurable_ind s) hG
  have hXm : Measurable (fun ω => ind s (π.stock t ω)) := (measurable_ind s).comp (meas_stock π t)
  rw [hXR.integral_fun_mul_eq_mul_integral hXm.aestronglyMeasurable
    (gain_integrable hm hint π L s t).aestronglyMeasurable]
  congr 1
  have hset : MeasurableSet {ω | s ≤ π.stock t ω} :=
    measurableSet_le measurable_const (meas_stock π t)
  have e : (fun ω => ind s (π.stock t ω)) = Set.indicator {ω | s ≤ π.stock t ω} 1 := by
    funext ω
    by_cases hω : s ≤ π.stock t ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | s ≤ π.stock t ω} from hω)]
      simp [ind, hω]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | s ≤ π.stock t ω} from hω)]
      simp [ind, hω]
  show ∫ ω, ind s (π.stock t ω) ∂π.P = _
  rw [e, integral_indicator_one hset, measureReal_def]

/-- The finite-block inequality. -/
lemma block_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (π : StationaryPolicy μ m) {z : ℝ}
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ z) (s : ℝ) (L : ℕ) (hL : m ≤ L) :
    (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P) / L *
        (π.P {ω | s ≤ π.stock 0 ω}).toReal ≤ π.meanExpiry := by
  -- expiry: integrability and stationarity
  have hX : ∀ j, Measurable (fun q : (ℕ → ℝ) × ℝ × ℝ => q.1 j) :=
    fun j => (measurable_pi_apply j).comp measurable_fst
  have hFE : Measurable (fun q : (ℕ → ℝ) × ℝ × ℝ => leftover (postOrder m q.1 q.2.1) q.2.2 0) :=
    meas_leftover (fun j => meas_postOrder m hX measurable_snd.fst j) measurable_snd.snd 0
  have hEint : ∀ t : ℤ, Integrable (π.expiryAt t) π.P := by
    intro t
    refine Integrable.mono' (integrable_const z) ?_ (ae_of_all _ fun ω => ?_)
    · exact (hFE.comp ((meas_x π t).prodMk ((meas_y π t).prodMk
        (meas_D π t)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (expiryAt_nonneg π ω t)]
      exact (expiry_le_stock hm π ω t).trans (hY t ω).2
  have hEstat : ∀ t : ℤ, ∫ ω, π.expiryAt t ω ∂π.P = π.meanExpiry :=
    fun t => stat_integral π _ hFE t
  -- the stock event: stationarity
  have hA : MeasurableSet
      {q : (ℕ → ℝ) × ℝ × ℝ | s ≤ ∑ k ∈ Finset.range m, postOrder m q.1 q.2.1 k} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun k _ => meas_postOrder m hX measurable_snd.fst k)
  have hPstat : ∀ t : ℤ, (π.P {ω | s ≤ π.stock t ω}).toReal =
      (π.P {ω | s ≤ π.stock 0 ω}).toReal := fun t =>
    congrArg ENNReal.toReal (stat_measure π _ hA t)
  -- integrability of the gains
  have hRint := gain_integrable hm hint π L s
  have hIRint : ∀ t : ℕ, Integrable
      (fun ω => ind s (π.stock t ω) * gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t) π.P := by
    intro t
    refine Integrable.mono' (hRint t).norm
      ((((measurable_ind s).comp (meas_stock π t)).aestronglyMeasurable).mul
        (hRint t).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    show ‖ind s (π.stock t ω) * gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t‖ ≤
      ‖gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t‖
    unfold ind
    split_ifs <;> simp
  -- the pathwise inequality, in expectation
  have hpath : ∀ᵐ ω ∂π.P,
      ∑ t ∈ Finset.range L, ind s (π.stock t ω) * gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t ≤
        ∑ t ∈ Finset.range L, π.expiryAt t ω := by
    filter_upwards [D_ae_nonneg hμ π] with ω hω
    exact pathwise hm π ω hω s L
  have hmono := integral_mono_ae (integrable_finsetSum (Finset.range L) fun t _ => hIRint t)
    (integrable_finsetSum (Finset.range L) fun t _ => hEint t) hpath
  rw [integral_finsetSum (Finset.range L) fun t _ => hIRint t,
    integral_finsetSum (Finset.range L) fun t _ => hEint t] at hmono
  simp only [indep_gain hm hint π L s, hEstat, hPstat] at hmono
  have hsumR : ∑ t ∈ Finset.range L, ∫ ω, gain m L (fun k : ℕ => π.D (k : ℤ) ω) s t ∂π.P =
      ∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P := by
    rw [← integral_finsetSum (Finset.range L) fun t _ => hRint t]
    congr 1
    funext ω
    exact gain_sum m L hm _ s
  rw [← Finset.mul_sum, hsumR, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmono
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
  linarith

end ExpiryFixedAux

open ExpiryFixedAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ) (hh : 0 < h) (hp : 0 < p)
    (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (s : ℝ) (hs : 0 ≤ s) (hsz : s ≤ nvTarget μ h p) :
    (∀ W : ℝ,
        Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P) / n)
          atTop (nhds W) →
        W * (π.P {ω | s ≤ π.stock 0 ω}).toReal ≤ π.meanExpiry) ∧
      ∀ L : ℕ, m ≤ L →
        (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P) / L *
            (π.P {ω | s ≤ π.stock 0 ω}).toReal ≤ π.meanExpiry := by
  have hfin : ∀ L : ℕ, m ≤ L →
      (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P) / L *
        (π.P {ω | s ≤ π.stock 0 ω}).toReal ≤ π.meanExpiry :=
    fun L hL => block_bound μ hμ hint m hm π hY s L hL
  refine ⟨fun W hW => ?_, hfin⟩
  have h1 : Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P) / n *
        (π.P {ω | s ≤ π.stock 0 ω}).toReal) atTop
      (nhds (W * (π.P {ω | s ≤ π.stock 0 ω}).toReal)) := hW.mul_const _
  exact le_of_tendsto h1 (eventually_atTop.2 ⟨m, fun n hn => hfin n hn⟩)
