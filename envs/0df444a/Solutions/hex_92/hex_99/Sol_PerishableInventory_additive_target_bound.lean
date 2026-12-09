-- Prove2me | solution 1 for PerishableInventory.additive_target_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:32:59.790222+00:00
-- url     : https://prove2.me/submissions/7c150c9b-7c4e-466f-bee8-7943056f8fde

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace AdditiveTargetAux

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

lemma wc_subset {m n : ℕ} {J J' : Finset ℕ} (hJ : J ∈ windowCollections m n) (hsub : J' ⊆ J) :
    J' ∈ windowCollections m n := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  show (∀ i ∈ J', i + m ≤ n) ∧ ∀ i ∈ J', ∀ j ∈ J', i < j → i + m ≤ j
  exact ⟨fun i hi => hJ'.1 i (hsub hi), fun i hi j hj hij => hJ'.2 i (hsub hi) j (hsub hj) hij⟩

lemma le_packing_pos {m n : ℕ} (hm : 1 ≤ m) (d y : ℕ → ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J, max 0 (windowSurplus m d y i) ≤ packing m n d y := by
  have hJ2 : J.filter (fun i => 0 ≤ windowSurplus m d y i) ∈ windowCollections m n :=
    wc_subset hJ (Finset.filter_subset _ _)
  have e : ∑ i ∈ J, max 0 (windowSurplus m d y i) =
      ∑ i ∈ J.filter (fun i => 0 ≤ windowSurplus m d y i), windowSurplus m d y i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hc
    · exact max_eq_right hc
    · exact max_eq_left (le_of_lt (not_le.1 hc))
  rw [e]
  exact le_packing hm d y hJ2

lemma pack_meas {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] (D : ℕ → Ω → ℝ)
    (hD : ∀ k, Measurable (D k)) (s : ℝ) :
    ∀ n, Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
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

/-! ### FIFO dynamics -/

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

lemma sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ j ∈ Finset.range m, postOrder m x r j = max (∑ j ∈ Finset.range m, x j) r := by
  have h1 : ∀ j, postOrder m x r j = x j +
      (if j = m - 1 then max 0 (r - ∑ i ∈ Finset.range m, x i) else 0) := by
    intro j
    by_cases hj : j = m - 1
    · simp only [postOrder, if_pos hj]
    · simp only [postOrder, if_neg hj, add_zero]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]
  rw [if_pos (Finset.mem_range.2 (by omega))]
  set I := ∑ j ∈ Finset.range m, x j
  rcases le_total I r with h | h
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ r - I), max_eq_right h]
    ring
  · rw [max_eq_left (by linarith : r - I ≤ 0), max_eq_left h, add_zero]

lemma stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg fun k _ => postOrder_nonneg (preInv_nonneg m d y t) _ k

lemma expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t :=
  leftover_nonneg (postOrder_nonneg (preInv_nonneg m d y t) _) _ _

lemma postOrder_max (m : ℕ) (x : ℕ → ℝ) (r : ℝ) :
    postOrder m x (max (∑ j ∈ Finset.range m, x j) r) = postOrder m x r := by
  funext k
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    congr 1
    rcases le_total (∑ j ∈ Finset.range m, x j) r with hr | hr
    · rw [max_eq_right hr]
    · rw [max_eq_left hr, sub_self, max_self,
        max_eq_left (by linarith : r - ∑ j ∈ Finset.range m, x j ≤ 0)]
  · simp only [postOrder, if_neg hk]

lemma stock_eq_max (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ j ∈ Finset.range m, preInv m d y t j) (y t) := by
  simp only [stockAfterOrder, postInv]
  exact sum_postOrder m hm _ _

/-- Following the post-order stock as requests reproduces the same dynamics. -/
lemma preInv_stock (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∀ t, preInv m d (fun t => stockAfterOrder m d y t) t = preInv m d y t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show ageStock m (postOrder m (preInv m d (fun t => stockAfterOrder m d y t) t)
      (stockAfterOrder m d y t)) (d t) = ageStock m (postOrder m (preInv m d y t) (y t)) (d t)
    rw [ih, stock_eq_max m hm d y t, postOrder_max]

lemma expiry_stock (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    expiry m d (fun t => stockAfterOrder m d y t) t = expiry m d y t := by
  show leftover (postOrder m (preInv m d (fun t => stockAfterOrder m d y t) t)
      (stockAfterOrder m d y t)) (d t) 0 = leftover (postOrder m (preInv m d y t) (y t)) (d t) 0
  rw [preInv_stock m hm d y t, stock_eq_max m hm d y t, postOrder_max]

/-- Disjoint windows force at least their surpluses of expiry. -/
lemma expiry_ge_windows (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (n : ℕ)
    {J : Finset ℕ} (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J, max 0 (stockAfterOrder m d y i - ∑ j ∈ Finset.range m, d (i + j)) ≤
      ∑ t ∈ Finset.range n, expiry m d y t := by
  have h1 := le_packing_pos hm d (fun t => stockAfterOrder m d y t) hJ
  have h2 := fifo_expiry_eq_packing m hm d (fun t => stockAfterOrder m d y t) hd
    (fun t => stock_nonneg m d y t) n
  have h3 : ∑ t ∈ Finset.range n, expiry m d (fun t => stockAfterOrder m d y t) t =
      ∑ t ∈ Finset.range n, expiry m d y t :=
    Finset.sum_congr rfl fun t _ => expiry_stock m hm d y t
  simp only [windowSurplus] at h1
  linarith

/-! ### Measurability -/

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

/-! ### Independence and the law of window demand -/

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

/-- The law of demand over one shelf life. -/
noncomputable def windowLaw (μ : Measure ℝ) (m : ℕ) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ => μ).map (fun c => ∑ j ∈ Finset.range m, c j)

lemma window_law {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m i : ℕ) :
    S.P.map (fun ω => ∑ k ∈ Finset.range m, S.D (i + k) ω) = windowLaw μ m := by
  have hX : Measurable (fun ω (t : ℕ) => S.D (t + i) ω) :=
    measurable_pi_lambda _ fun t => demand_meas S (t + i)
  have hf : Measurable (fun c : ℕ → ℝ => ∑ j ∈ Finset.range m, c j) :=
    Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  unfold windowLaw
  rw [← demand_law_shift S i, Measure.map_map hf hX]
  congr 1
  funext ω
  show ∑ k ∈ Finset.range m, S.D (i + k) ω = ∑ j ∈ Finset.range m, S.D (j + i) ω
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm]

instance windowLaw_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (windowLaw μ m) :=
  Measure.isProbabilityMeasure_map
    (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).aemeasurable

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

/-- Window demand from period i is independent of the information at period i. -/
lemma indep_window {μ : Measure ℝ} (S : DemandEnv μ) (m i : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 i] Y) :
    IndepFun Y (fun ω => ∑ k ∈ Finset.range m, S.D (i + k) ω) S.P := by
  have hind := augSeq_iIndep S i Y hY
  have hmeas : ∀ j, Measurable (augSeq S i Y j) := by
    intro j
    cases j with
    | zero => exact hY.mono (S.𝓕.le i) le_rfl
    | succ l => exact demand_meas S (i + l)
  have h0 : (0 : ℕ) ∉ (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
  have h1 := hind.indepFun_finsetSum_of_notMem hmeas h0
  have e : (∑ j ∈ (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩, augSeq S i Y j) =
      fun ω => ∑ k ∈ Finset.range m, S.D (i + k) ω := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_map]
    rfl
  rw [e] at h1
  exact h1.symm

lemma lintegral_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X) (hind : IndepFun Y X P)
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G (Y ω, X ω) ∂P = ∫⁻ ω, (∫⁻ x, G (Y ω, x) ∂(P.map X)) ∂P := by
  have hlaw : P.map (fun ω => (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← lintegral_map hG (hY.prodMk hX), hlaw, lintegral_prod _ hG.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' (ν := P.map X) hG) hY]

/-! ### The one-period loss and the newsvendor target -/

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

/-! ### The order-up-to level s₀ -/

lemma window_law_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (s : ℝ) : S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s} = windowLaw μ m (Set.Iic s) := by
  rw [← window_law S m 0, Measure.map_apply
    (Finset.measurable_sum _ fun j _ => demand_meas S (0 + j)) measurableSet_Iic]
  congr 1
  ext ω
  simp

lemma windowLaw_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) : windowLaw μ m (Set.Iio 0) = 0 := by
  have hZ : Measurable (fun ω => ∑ k ∈ Finset.range m, S.D (0 + k) ω) :=
    Finset.measurable_sum _ fun j _ => demand_meas S (0 + j)
  rw [← window_law S m 0, Measure.map_apply hZ measurableSet_Iio]
  have hae : ∀ᵐ ω ∂S.P, 0 ≤ ∑ k ∈ Finset.range m, S.D (0 + k) ω := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    exact Finset.sum_nonneg fun k _ => hω _
  rw [ae_iff] at hae
  convert hae using 2
  ext ω
  simp

lemma target_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (m : ℕ) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) :
    0 ≤ additiveTarget S m h p w ∧
      (p + h) * μ.real (Set.Iio (additiveTarget S m h p w)) +
        w * (windowLaw μ m).real (Set.Iio (additiveTarget S m h p w)) ≤ p := by
  set ν := windowLaw μ m with hν
  set A : Set ℝ := {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
    w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal} with hA
  have hs₀ : additiveTarget S m h p w = sInf A := rfl
  have hF : ∀ s, (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal = ν.real (Set.Iic s) := by
    intro s
    rw [window_law_Iic S m s, measureReal_def]
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hph : p < p + h := by linarith
  have hAne : A.Nonempty := by
    have hq1 : p / (p + h) < 1 := (div_lt_one (by linarith)).2 hph
    have h1 : ∀ᶠ y in atTop, p / (p + h) < cdf μ y :=
      (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hq1)
    obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
    refine ⟨y, hy2, ?_⟩
    rw [hcdf]
    have h2 : p ≤ (p + h) * cdf μ y := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < p + h)).1 hy1
      linarith
    have h3 : 0 ≤ w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ y}).toReal :=
      mul_nonneg hw ENNReal.toReal_nonneg
    linarith
  have hAbdd : BddBelow A := ⟨0, fun y hy => hy.1⟩
  have hz0 : 0 ≤ sInf A := le_csInf hAne (fun y hy => hy.1)
  refine ⟨by rw [hs₀]; exact hz0, ?_⟩
  rw [hs₀]
  set z := sInf A
  -- below the target the right-hand side is at most p
  have hbelow : ∀ y < z, (p + h) * μ.real (Set.Iic y) + w * ν.real (Set.Iic y) ≤ p := by
    intro y hy
    by_cases hy0 : y < 0
    · have h1 : μ.real (Set.Iic y) = 0 := by
        rw [measureReal_def]
        have : μ (Set.Iic y) = 0 :=
          le_antisymm ((measure_mono (fun x hx => lt_of_le_of_lt hx hy0)).trans hμ.le) zero_le
        rw [this, ENNReal.toReal_zero]
      have h2 : ν.real (Set.Iic y) = 0 := by
        rw [measureReal_def]
        have : ν (Set.Iic y) = 0 :=
          le_antisymm ((measure_mono (fun x hx => lt_of_le_of_lt hx hy0)).trans
            (windowLaw_Iio_zero hμ S m).le) zero_le
        rw [this, ENNReal.toReal_zero]
      rw [h1, h2]
      linarith
    · push_neg at hy0
      have hnot : y ∉ A := fun hyA => absurd (csInf_le hAbdd hyA) (not_le.2 hy)
      have hlt : ¬ (p ≤ (p + h) * (μ (Set.Iic y)).toReal +
          w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ y}).toReal) := fun hc => hnot ⟨hy0, hc⟩
      rw [hF] at hlt
      rw [measureReal_def]
      linarith [not_le.1 hlt]
  -- pass to the left limit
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
  have hlimμ : Tendsto (fun n : ℕ => μ.real (Set.Iic (z - 1 / ((n : ℝ) + 1)))) atTop
      (nhds (μ.real (Set.Iio z))) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [← hU] at h1
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
  have hlimν : Tendsto (fun n : ℕ => ν.real (Set.Iic (z - 1 / ((n : ℝ) + 1)))) atTop
      (nhds (ν.real (Set.Iio z))) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rw [← hU] at h1
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h1
  have hlim := (hlimμ.const_mul (p + h)).add (hlimν.const_mul w)
  refine le_of_tendsto' hlim fun n => hbelow _ ?_
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-! ### Comparing with an arbitrary stock -/

noncomputable def phi (s y z : ℝ) : ℝ := max 0 (s - z) - max 0 (min y s - z)

lemma phi_nonneg (s y z : ℝ) : 0 ≤ phi s y z := by
  unfold phi
  have : min y s - z ≤ s - z := by linarith [min_le_right y s]
  linarith [max_le_max (le_refl (0 : ℝ)) this]

lemma phi_le (s y z : ℝ) : phi s y z ≤ |s| + |y| := by
  unfold phi
  have hb : min y s ≤ s := min_le_right y s
  have key : max 0 (s - z) - max 0 (min y s - z) ≤ s - min y s := by
    rcases le_total z (min y s) with hz | hz
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ s - z),
        max_eq_right (by linarith : (0 : ℝ) ≤ min y s - z)]
      linarith
    · rw [max_eq_left (by linarith : min y s - z ≤ 0)]
      rcases le_total z s with hzs | hzs
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ s - z)]
        linarith
      · rw [max_eq_left (by linarith : s - z ≤ 0)]
        linarith
  have h2 : s - min y s ≤ |s| + |y| := by
    rcases le_total y s with hys | hys
    · rw [min_eq_left hys]
      linarith [le_abs_self s, neg_le_abs y]
    · rw [min_eq_right hys]
      linarith [abs_nonneg s, abs_nonneg y]
  linarith

lemma phi_meas (s : ℝ) : Measurable (fun q : ℝ × ℝ => phi s q.1 q.2) := by
  unfold phi
  fun_prop

lemma phi_le_Iio {s y : ℝ} (hy : y < s) (z : ℝ) :
    phi s y z ≤ (s - y) * (Set.Iio s).indicator 1 z := by
  unfold phi
  rw [min_eq_left hy.le]
  simp only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply]
  by_cases hz : z < s
  · rw [if_pos hz, mul_one, max_eq_right (by linarith : (0 : ℝ) ≤ s - z)]
    linarith [le_max_right (0 : ℝ) (y - z)]
  · rw [if_neg hz, mul_zero]
    push_neg at hz
    rw [max_eq_left (by linarith : s - z ≤ 0), max_eq_left (by linarith : y - z ≤ 0)]
    norm_num

lemma phi_eq_zero {s y : ℝ} (hy : s ≤ y) (z : ℝ) : phi s y z = 0 := by
  unfold phi
  rw [min_eq_right hy, sub_self]

lemma phi_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (s y w : ℝ) :
    Integrable (fun z => w * phi s y z) ν := by
  have hm : Measurable (fun z => phi s y z) :=
    (phi_meas s).comp (measurable_const.prodMk measurable_id)
  refine (Integrable.mono' (integrable_const (|s| + |y|)) hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)).const_mul w
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg s y z)]
  exact phi_le s y z

/-- The cost of any stock y ≥ 0 above the newsvendor cost covers the expected loss of window
surplus from holding min y s₀ instead of s₀. -/
lemma gap_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (y : ℝ) (hy : 0 ≤ y) :
    nvCost μ h p + ∫ z, w * phi (additiveTarget S m h p w) y z ∂(windowLaw μ m) ≤
      mismatch μ h p y := by
  set s₀ := additiveTarget S m h p w with hs₀
  set ν := windowLaw μ m with hν
  obtain ⟨_, hleft⟩ := target_spec μ hμ m hh hp hw S
  rw [← hs₀] at hleft
  rcases le_total s₀ y with hsy | hys
  · have h0 : ∫ z, w * phi s₀ y z ∂ν = 0 := by
      simp only [phi_eq_zero hsy, mul_zero, integral_zero]
    rw [h0, add_zero]
    exact nvCost_le_mismatch μ hμ hint hh hp y
  · rcases eq_or_lt_of_le hys with heq | hlt
    · rw [heq]
      have h0 : ∫ z, w * phi s₀ s₀ z ∂ν = 0 := by
        simp only [phi_eq_zero (le_refl s₀), mul_zero, integral_zero]
      rw [h0, add_zero]
      exact nvCost_le_mismatch μ hμ hint hh hp s₀
    · have hA : ∫ z, w * phi s₀ y z ∂ν ≤ w * ((s₀ - y) * ν.real (Set.Iio s₀)) := by
        have hI : Integrable (fun z => w * ((s₀ - y) * (Set.Iio s₀).indicator 1 z)) ν :=
          (((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul (s₀ - y)).const_mul w
        have h1 : ∫ z, w * phi s₀ y z ∂ν ≤
            ∫ z, w * ((s₀ - y) * (Set.Iio s₀).indicator 1 z) ∂ν :=
          integral_mono (phi_integrable ν s₀ y w) hI fun z =>
            mul_le_mul_of_nonneg_left (phi_le_Iio hlt z) hw
        have h2 : ∫ z, w * ((s₀ - y) * (Set.Iio s₀).indicator 1 z) ∂ν =
            w * ((s₀ - y) * ν.real (Set.Iio s₀)) := by
          rw [integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Iio]
        linarith
      have hg := mismatch_sub_ge μ hint hh.le hp.le y s₀ (Set.Iio s₀) measurableSet_Iio
        (sub_ge_Iio hh.le hp.le y s₀)
      have hB := nvCost_le_mismatch μ hμ hint hh hp s₀
      have hpos : 0 < s₀ - y := sub_pos.2 hlt
      nlinarith [mul_nonneg hpos.le (by linarith : (0 : ℝ) ≤
        p - (p + h) * μ.real (Set.Iio s₀) - w * ν.real (Set.Iio s₀))]

/-! ### A lower bound for every policy -/

lemma avg_eq (n : ℕ) (hn : 1 ≤ n) (B x : ℝ) (hB : 0 ≤ B) (hx : 0 ≤ x) :
    (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal B + ENNReal.ofReal x) =
      ENNReal.ofReal (B + x / n) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul,
    ENNReal.ofReal_add hB (div_nonneg hx hn'.le), ENNReal.ofReal_div_of_pos hn',
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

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

lemma cost_lower {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {m : ℕ} (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) {s : ℝ}
    (hg : ∀ y, 0 ≤ y → nvCost μ h p + ∫ z, w * phi s y z ∂(windowLaw μ m) ≤ mismatch μ h p y)
    (E : DemandEnv μ) (π : Policy E) (n : ℕ) :
    (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
        ENNReal.ofReal (w * ∫ ω, packing m n (fun k => E.D k ω) (fun _ => s) ∂E.P) ≤
      ∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => E.D k ω) (fun k => π.y k ω) t) ∂E.P := by
  have hB0 : 0 ≤ nvCost μ h p := nvCost_nonneg μ hh.le hp.le
  have hDm : ∀ k, Measurable (E.D k) := demand_meas E
  have hDint : ∀ k, Integrable (E.D k) E.P := by
    intro k
    have h1 : Integrable id (E.P.map (E.D k)) := by rw [E.law k]; exact hint
    exact (integrable_map_measure h1.aestronglyMeasurable (hDm k).aemeasurable).1 h1
  have hYF : ∀ t, Measurable[E.𝓕 t]
      (fun ω => stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) :=
    fun t => meas_stock E π m t
  have hY : ∀ t, Measurable
      (fun ω => stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) :=
    fun t => (hYF t).mono (E.𝓕.le t) le_rfl
  have hZ : ∀ t, Measurable (fun ω => ∑ k ∈ Finset.range m, E.D (t + k) ω) :=
    fun t => Finset.measurable_sum _ fun k _ => hDm (t + k)
  -- step 1: split each period's cost
  have hsplit : ∀ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => E.D k ω) (fun k => π.y k ω) t) =
      ∑ t ∈ Finset.range n, ENNReal.ofReal (lossAt h p
          (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) (E.D t ω)) +
        ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
          expiry m (fun k => E.D k ω) (fun k => π.y k ω) t) := by
    intro ω
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ =>
      mul_nonneg hw (expiry_nonneg m _ _ t), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ENNReal.ofReal_add (lossAt_nonneg hh.le hp.le _ _)
      (mul_nonneg hw (expiry_nonneg m _ _ t))
  -- step 2: each period costs at least the newsvendor cost plus the expected window loss
  have hper : ∀ t, ∫⁻ ω, ENNReal.ofReal (lossAt h p
      (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) (E.D t ω)) ∂E.P =
      ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)) ∂E.P := by
    intro t
    have hind : IndepFun (fun ω => stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
        (E.D t) E.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (E.indep t).symm (hYF t).comap_le
    have hG : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (lossAt h p q.1 q.2)) :=
      (lossAt_meas2 h p).ennreal_ofReal
    have h1 := lintegral_indep (hY t) (hDm t) hind _ hG
    rw [E.law t] at h1
    refine h1.trans (lintegral_congr fun ω => ?_)
    exact mismatch_lintegral μ hint hh.le hp.le _
  have hwin : ∀ t, ∫⁻ ω, ENNReal.ofReal (w * phi s
      (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
      (∑ k ∈ Finset.range m, E.D (t + k) ω)) ∂E.P =
      ∫⁻ ω, ENNReal.ofReal (∫ z, w * phi s
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) z ∂(windowLaw μ m)) ∂E.P := by
    intro t
    have hind := indep_window E m t _ (hYF t)
    have hG : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (w * phi s q.1 q.2)) :=
      (measurable_const.mul (phi_meas s)).ennreal_ofReal
    have h1 := lintegral_indep (hY t) (hZ t) hind _ hG
    rw [window_law E m t] at h1
    refine h1.trans (lintegral_congr fun ω => ?_)
    exact (ofReal_integral_eq_lintegral_ofReal (phi_integrable _ s _ w)
      (ae_of_all _ fun z => mul_nonneg hw (phi_nonneg s _ z))).symm
  have hperiod : ∀ t, ENNReal.ofReal (nvCost μ h p) +
      ∫⁻ ω, ENNReal.ofReal (∫ z, w * phi s
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) z ∂(windowLaw μ m)) ∂E.P ≤
      ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) (E.D t ω)) ∂E.P := by
    intro t
    rw [hper t]
    have hconst : ∫⁻ _ : E.Ω, ENNReal.ofReal (nvCost μ h p) ∂E.P = ENNReal.ofReal (nvCost μ h p) := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [← hconst, ← lintegral_add_left measurable_const]
    refine lintegral_mono fun ω => ?_
    have hy0 := stock_nonneg m (fun j => E.D j ω) (fun j => π.y j ω) t
    have hA0 : 0 ≤ ∫ z, w * phi s (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) z
        ∂(windowLaw μ m) := integral_nonneg fun z => mul_nonneg hw (phi_nonneg s _ z)
    rw [← ENNReal.ofReal_add hB0 hA0]
    exact ENNReal.ofReal_le_ofReal (hg _ hy0)
  -- step 3: the pathwise expiry comparison
  have hpath : ∀ᵐ ω ∂E.P,
      ENNReal.ofReal (w * packing m n (fun k => E.D k ω) (fun _ => s)) ≤
        ∑ t ∈ Finset.range (n + 1 - m), ENNReal.ofReal (w * phi s
          (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
          (∑ k ∈ Finset.range m, E.D (t + k) ω)) +
        ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
          expiry m (fun k => E.D k ω) (fun k => π.y k ω) t) := by
    filter_upwards [demand_ae_nonneg hμ E] with ω hω
    set d : ℕ → ℝ := fun k => E.D k ω with hd
    set y : ℕ → ℝ := fun k => π.y k ω with hy
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg hw (phi_nonneg s _ _),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => mul_nonneg hw (phi_nonneg s _ _))
        (mul_nonneg hw (Finset.sum_nonneg fun t _ => expiry_nonneg m _ _ t))]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.mul_sum, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hw
    obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun _ => s)
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    have hsub : J ⊆ Finset.range (n + 1 - m) := fun i hi =>
      Finset.mem_range.2 (by have := hJ'.1 i hi; omega)
    have hwin2 := expiry_ge_windows m hm d y hω n hJ
    have hstep : ∀ i ∈ J, windowSurplus m d (fun _ => s) i ≤
        max 0 (stockAfterOrder m d y i - ∑ j ∈ Finset.range m, d (i + j)) +
          phi s (stockAfterOrder m d y i) (∑ k ∈ Finset.range m, d (i + k)) := by
      intro i _
      simp only [windowSurplus, phi]
      have h1 : min (stockAfterOrder m d y i) s - ∑ k ∈ Finset.range m, d (i + k) ≤
          stockAfterOrder m d y i - ∑ j ∈ Finset.range m, d (i + j) := by
        linarith [min_le_left (stockAfterOrder m d y i) s]
      have h2 := max_le_max (le_refl (0 : ℝ)) h1
      linarith [le_max_right (0 : ℝ) (s - ∑ k ∈ Finset.range m, d (i + k))]
    have hphi : ∑ i ∈ J, phi s (stockAfterOrder m d y i) (∑ k ∈ Finset.range m, d (i + k)) ≤
        ∑ t ∈ Finset.range (n + 1 - m),
          phi s (stockAfterOrder m d y t) (∑ k ∈ Finset.range m, d (t + k)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => phi_nonneg s _ _
    rw [e]
    calc ∑ i ∈ J, windowSurplus m d (fun _ => s) i
        ≤ ∑ i ∈ J, (max 0 (stockAfterOrder m d y i - ∑ j ∈ Finset.range m, d (i + j)) +
            phi s (stockAfterOrder m d y i) (∑ k ∈ Finset.range m, d (i + k))) :=
          Finset.sum_le_sum hstep
      _ = ∑ i ∈ J, max 0 (stockAfterOrder m d y i - ∑ j ∈ Finset.range m, d (i + j)) +
            ∑ i ∈ J, phi s (stockAfterOrder m d y i) (∑ k ∈ Finset.range m, d (i + k)) :=
          Finset.sum_add_distrib
      _ ≤ _ := by linarith
  -- step 4: assemble
  have hInt : Integrable (fun ω => packing m n (fun k => E.D k ω) (fun _ => s)) E.P :=
    pack_integrable hm E.D hDm hDint s n
  have hpackL : ENNReal.ofReal (w * ∫ ω, packing m n (fun k => E.D k ω) (fun _ => s) ∂E.P) =
      ∫⁻ ω, ENNReal.ofReal (w * packing m n (fun k => E.D k ω) (fun _ => s)) ∂E.P := by
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hInt.const_mul w)
      (ae_of_all _ fun ω => mul_nonneg hw (pack_nonneg hm _ s n))
  have hsubset : Finset.range (n + 1 - m) ⊆ Finset.range n :=
    Finset.range_subset_range.2 (by omega)
  have hφm : ∀ t, Measurable (fun ω => ENNReal.ofReal (w * phi s
      (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
      (∑ k ∈ Finset.range m, E.D (t + k) ω))) := fun t =>
    ((measurable_const.mul (phi_meas s)).comp ((hY t).prodMk (hZ t))).ennreal_ofReal
  have hstep1 : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) (E.D t ω)) ∂E.P +
      ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
        expiry m (fun k => E.D k ω) (fun k => π.y k ω) t) ∂E.P ≤
      ∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => E.D k ω) (fun k => π.y k ω) t) ∂E.P := by
    rw [lintegral_congr fun ω => hsplit ω]
    refine le_trans ?_ (le_lintegral_add _ _)
    gcongr
    exact sum_lintegral_le E.P _ _
  have hstep2 : (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
      ∑ t ∈ Finset.range (n + 1 - m), ∫⁻ ω, ENNReal.ofReal (w * phi s
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
        (∑ k ∈ Finset.range m, E.D (t + k) ω)) ∂E.P ≤
      ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) (E.D t ω)) ∂E.P := by
    rw [Finset.sum_congr rfl fun t _ => hwin t]
    calc (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
          ∑ t ∈ Finset.range (n + 1 - m), ∫⁻ ω, ENNReal.ofReal (∫ z, w * phi s
            (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) z
              ∂(windowLaw μ m)) ∂E.P
        ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (nvCost μ h p) +
          ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (∫ z, w * phi s
            (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) z
              ∂(windowLaw μ m)) ∂E.P := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          refine add_le_add le_rfl ?_
          exact Finset.sum_le_sum_of_subset hsubset
      _ = ∑ t ∈ Finset.range n, (ENNReal.ofReal (nvCost μ h p) +
          ∫⁻ ω, ENNReal.ofReal (∫ z, w * phi s
            (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t) z
              ∂(windowLaw μ m)) ∂E.P) := Finset.sum_add_distrib.symm
      _ ≤ _ := Finset.sum_le_sum fun t _ => hperiod t
  have hstep3 : ENNReal.ofReal (w * ∫ ω, packing m n (fun k => E.D k ω) (fun _ => s) ∂E.P) ≤
      ∑ t ∈ Finset.range (n + 1 - m), ∫⁻ ω, ENNReal.ofReal (w * phi s
        (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
        (∑ k ∈ Finset.range m, E.D (t + k) ω)) ∂E.P +
      ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
        expiry m (fun k => E.D k ω) (fun k => π.y k ω) t) ∂E.P := by
    rw [hpackL]
    refine (lintegral_mono_ae hpath).trans (le_of_eq ?_)
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ => hφm t),
      lintegral_finsetSum _ fun t _ => hφm t]
  calc (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
        ENNReal.ofReal (w * ∫ ω, packing m n (fun k => E.D k ω) (fun _ => s) ∂E.P)
      ≤ (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
          (∑ t ∈ Finset.range (n + 1 - m), ∫⁻ ω, ENNReal.ofReal (w * phi s
            (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
            (∑ k ∈ Finset.range m, E.D (t + k) ω)) ∂E.P +
          ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
            expiry m (fun k => E.D k ω) (fun k => π.y k ω) t) ∂E.P) :=
        add_le_add le_rfl hstep3
    _ = ((n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
          ∑ t ∈ Finset.range (n + 1 - m), ∫⁻ ω, ENNReal.ofReal (w * phi s
            (stockAfterOrder m (fun j => E.D j ω) (fun j => π.y j ω) t)
            (∑ k ∈ Finset.range m, E.D (t + k) ω)) ∂E.P) +
          ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
            expiry m (fun k => E.D k ω) (fun k => π.y k ω) t) ∂E.P := (add_assoc _ _ _).symm
    _ ≤ _ := le_trans (add_le_add hstep2 le_rfl) hstep1

/-- The mean packing value does not depend on the environment. -/
lemma pack_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    (E : DemandEnv μ) (s : ℝ) (n : ℕ) :
    ∫ ω, packing m n (fun k => E.D k ω) (fun _ => s) ∂E.P =
      ∫ c, packing m n c (fun _ => s) ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  have hX : Measurable (fun ω (t : ℕ) => E.D (t + 0) ω) :=
    measurable_pi_lambda _ fun t => demand_meas E (t + 0)
  have hF : Measurable (fun c : ℕ → ℝ => packing m n c (fun _ => s)) :=
    pack_meas hm (fun j (c : ℕ → ℝ) => c j) (fun j => measurable_pi_apply j) s n
  rw [← demand_law_shift E 0, integral_map hX.aemeasurable hF.aestronglyMeasurable]
  simp only [add_zero]

end AdditiveTargetAux

open AdditiveTargetAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (S : DemandEnv μ) :
    avgCost S m h p w (fun _ _ => additiveTarget S m h p w) - optCost μ m h p w ≤
      ENNReal.ofReal (mismatch μ h p (additiveTarget S m h p w) - nvCost μ h p) := by
  set s₀ := additiveTarget S m h p w with hs₀
  obtain ⟨hs0, _⟩ := target_spec μ hμ m hh hp hw S
  rw [← hs₀] at hs0
  obtain ⟨W, hW, hC⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S s₀ hs0
  have hg : ∀ y, 0 ≤ y → nvCost μ h p + ∫ z, w * phi s₀ y z ∂(windowLaw μ m) ≤
      mismatch μ h p y := fun y hy => gap_bound μ hμ hint m hh hp hw S y hy
  have hB0 : 0 ≤ nvCost μ h p := nvCost_nonneg μ hh.le hp.le
  have hW0 : 0 ≤ W := by
    refine ge_of_tendsto' hW fun n => div_nonneg (integral_nonneg fun ω => ?_) (Nat.cast_nonneg n)
    exact pack_nonneg hm _ s₀ n
  -- every policy costs at least B + w W
  have hO : ENNReal.ofReal (nvCost μ h p + w * W) ≤ optCost μ m h p w := by
    unfold optCost
    refine le_iInf₂ fun E π => ?_
    unfold avgCost
    have hEq : ∀ n, ∫ ω, packing m n (fun k => E.D k ω) (fun _ => s₀) ∂E.P =
        ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s₀) ∂S.P :=
      fun n => (pack_mean hm E s₀ n).trans (pack_mean hm S s₀ n).symm
    have hlow : Tendsto (fun n : ℕ => ENNReal.ofReal (nvCost μ h p +
        w * (∫ ω, packing m n (fun k => E.D k ω) (fun _ => s₀) ∂E.P) / n)) atTop
        (nhds (ENNReal.ofReal (nvCost μ h p + w * W))) := by
      have h1 : Tendsto (fun n : ℕ => nvCost μ h p +
          w * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => s₀) ∂S.P) / n)) atTop
          (nhds (nvCost μ h p + w * W)) := (hW.const_mul w).const_add _
      refine ENNReal.tendsto_ofReal (h1.congr fun n => ?_)
      rw [hEq n, mul_div_assoc]
    rw [← hlow.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcl := cost_lower hμ hint hm hh hp hw hg E π n
    have hx : 0 ≤ w * ∫ ω, packing m n (fun k => E.D k ω) (fun _ => s₀) ∂E.P :=
      mul_nonneg hw (integral_nonneg fun ω => pack_nonneg hm _ s₀ n)
    rw [← avg_eq n hn _ _ hB0 hx]
    exact mul_le_mul_right hcl _
  have hBW : 0 ≤ nvCost μ h p + w * W := add_nonneg hB0 (mul_nonneg hw hW0)
  rw [hC]
  calc ENNReal.ofReal (mismatch μ h p s₀ + w * W) - optCost μ m h p w
      ≤ ENNReal.ofReal (mismatch μ h p s₀ + w * W) - ENNReal.ofReal (nvCost μ h p + w * W) :=
        tsub_le_tsub_left hO _
    _ = ENNReal.ofReal (mismatch μ h p s₀ + w * W - (nvCost μ h p + w * W)) :=
        (ENNReal.ofReal_sub _ hBW).symm
    _ = ENNReal.ofReal (mismatch μ h p s₀ - nvCost μ h p) := by
        congr 1
        ring
