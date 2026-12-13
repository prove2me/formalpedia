-- Prove2me | solution 1 for PerishableInventory.moved_windows_expiry_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:04.598784+00:00
-- url     : https://prove2.me/submissions/196e8c09-df3d-4333-8a02-8f8e73308aa7

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Proof of `moved_windows_expiry_bound` (Theorem 2, Step 2, of "A 1.543 Guarantee for
Base-Stock Policies in Perishable Inventory Systems"). The first `n` demands of every environment
have law `μ^n`, so `E P_n(s)` is computed on the product space of i.i.d. pairs `(D_t, B_t)` with an
independent coin `B_t`. A date is low if `D_t < z*`, or `D_t = z*` and the coin succeeds; the coin
makes `P(low) = ρ` exactly. In a run of low dates, the starts of all-low windows are grouped into
blocks of `m` counted back from the last start, and the last start of each block is selected.
Pathwise, `P_n(s) ≤ Σ_{c<n} T_c` with `T_c = 1{sel_c} H_c + 1{uns_c} (H_c - H_{c+1})⁺` and
`H_c = (s - Z_c)⁺`. The run after a window is independent of it, so `E 1{sel_c} H_c ≤ λ E(s - Z)⁺`,
and exchangeability of the demands of dates `c + 1, …, c + m` gives
`E 1{uns_c} (H_c - H_{c+1})⁺ ≤ (1 - λ) ρ^(m-1) E(s - D)⁺ / m`. -/

/-! ## Path quantities -/

/-- The run of `low` dates starting at `k` has length `q m + r` for some `q`. -/
def mwe_run (low : ℕ → Prop) (m k r : ℕ) : Prop :=
  ∃ q : ℕ, (∀ j < q * m + r, low (k + j)) ∧ ¬ low (k + (q * m + r))

/-- Start `i` is selected: its window is all low and the run after it has length in `mℕ`. -/
def mwe_sel (low : ℕ → Prop) (m i : ℕ) : Prop :=
  (∀ j < m, low (i + j)) ∧ mwe_run low m (i + m) 0

/-- Start `i` is an unselected all-low start (then date `i + m` is low as well). -/
def mwe_uns (low : ℕ → Prop) (m i : ℕ) : Prop :=
  (∀ j < m + 1, low (i + j)) ∧ ¬ mwe_run low m (i + m + 1) (m - 1)

/-- Positive surplus `H_i = (s - Z_i)⁺` of window `i`. -/
noncomputable def mwe_H (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  max 0 (s - ∑ j ∈ Finset.range m, d (i + j))

/-- Gain `(H_i - H_{i+1})⁺` from moving window `i + 1` back to `i`. -/
noncomputable def mwe_X (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  max 0 (mwe_H m s d i - mwe_H m s d (i + 1))

open Classical in
/-- Charge of start `i`. -/
noncomputable def mwe_T (low : ℕ → Prop) (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if mwe_sel low m i then mwe_H m s d i else 0) + (if mwe_uns low m i then mwe_X m s d i else 0)

lemma mwe_H_nonneg (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) : 0 ≤ mwe_H m s d i := le_max_left _ _

lemma mwe_X_nonneg (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) : 0 ≤ mwe_X m s d i := le_max_left _ _

lemma mwe_T_nonneg (low : ℕ → Prop) (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) :
    0 ≤ mwe_T low m s d i := by
  unfold mwe_T
  have h1 := mwe_H_nonneg m s d i
  have h2 := mwe_X_nonneg m s d i
  split_ifs <;> linarith

/-- Every window is covered by the charges of its own starts. -/
lemma mwe_window (low : ℕ → Prop) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (d : ℕ → ℝ)
    (hd : ∀ t, 0 ≤ d t) (hlow : ∀ t, d t < s → low t) (hfin : ∀ t, ∃ L, ¬ low (t + L))
    (i : ℕ) : mwe_H m s d i ≤ ∑ k ∈ Finset.range m, mwe_T low m s d (i + k) := by
  classical
  have hT : ∀ c, 0 ≤ mwe_T low m s d c := mwe_T_nonneg low m s d
  by_cases hH : mwe_H m s d i = 0
  · rw [hH]; exact Finset.sum_nonneg (fun k _ => hT _)
  have hHpos : 0 < s - ∑ j ∈ Finset.range m, d (i + j) := by
    unfold mwe_H at hH
    by_contra hc
    exact hH (max_eq_left (not_lt.1 hc))
  have hall : ∀ j < m, low (i + j) := by
    intro j hj
    apply hlow
    have : d (i + j) ≤ ∑ j ∈ Finset.range m, d (i + j) :=
      Finset.single_le_sum (f := fun j => d (i + j)) (fun k _ => hd _) (Finset.mem_range.2 hj)
    linarith
  set L := Nat.find (hfin i) with hLdef
  have hL : ¬ low (i + L) := Nat.find_spec (hfin i)
  have hLmin : ∀ l < L, low (i + l) := by
    intro l hl
    have := Nat.find_min (hfin i) hl
    simpa using this
  have hmL : m ≤ L := by
    by_contra hc
    exact hL (hall L (by omega))
  set r := (L - m) % m with hr_def
  set q := (L - m) / m with hq_def
  have hr : r < m := Nat.mod_lt _ (by omega)
  have hqr : q * m + r = L - m := Nat.div_add_mod' (L - m) m
  have hsel : mwe_sel low m (i + r) := by
    refine ⟨fun j hj => ?_, q, fun j hj => ?_, ?_⟩
    · have := hLmin (r + j) (by omega)
      rwa [← add_assoc] at this
    · have := hLmin (r + m + j) (by omega)
      rwa [show i + (r + m + j) = i + r + m + j by ring] at this
    · rw [show i + r + m + (q * m + 0) = i + L by omega]
      exact hL
  have huns : ∀ k < r, mwe_uns low m (i + k) := by
    intro k hk
    refine ⟨fun j hj => ?_, ?_⟩
    · have := hLmin (k + j) (by omega)
      rwa [← add_assoc] at this
    · rintro ⟨q', hq'1, hq'2⟩
      set Y := q' * m with hY
      have hge : L ≤ k + m + 1 + (Y + (m - 1)) := by
        by_contra hc
        apply hq'2
        have := hLmin (k + m + 1 + (Y + (m - 1))) (by omega)
        rwa [show i + (k + m + 1 + (Y + (m - 1))) = i + k + m + 1 + (Y + (m - 1)) by ring]
          at this
      have hle : k + m + 1 + (Y + (m - 1)) ≤ L := by
        by_contra hc
        apply hL
        have := hq'1 (L - (k + m + 1)) (by omega)
        rwa [show i + k + m + 1 + (L - (k + m + 1)) = i + L by omega] at this
      have e : L - m = k + (q' + 1) * m := by
        rw [add_mul, one_mul]
        omega
      have hk' : (L - m) % m = k := by
        rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have htel : mwe_H m s d i ≤ mwe_H m s d (i + r)
      + ∑ k ∈ Finset.range r, mwe_X m s d (i + k) := by
    have e : ∑ k ∈ Finset.range r, (mwe_H m s d (i + k) - mwe_H m s d (i + (k + 1)))
        = mwe_H m s d (i + 0) - mwe_H m s d (i + r) :=
      Finset.sum_range_sub' (fun k => mwe_H m s d (i + k)) r
    have hle : ∑ k ∈ Finset.range r, (mwe_H m s d (i + k) - mwe_H m s d (i + (k + 1)))
        ≤ ∑ k ∈ Finset.range r, mwe_X m s d (i + k) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      unfold mwe_X
      rw [← add_assoc]
      exact le_max_right _ _
    rw [add_zero] at e
    linarith
  have h1 : mwe_H m s d (i + r) ≤ mwe_T low m s d (i + r) := by
    unfold mwe_T
    rw [if_pos hsel]
    have := mwe_X_nonneg m s d (i + r)
    split_ifs <;> linarith
  have h2 : ∀ k ∈ Finset.range r, mwe_X m s d (i + k) ≤ mwe_T low m s d (i + k) := by
    intro k hk
    unfold mwe_T
    rw [if_pos (huns k (Finset.mem_range.1 hk))]
    have := mwe_H_nonneg m s d (i + k)
    split_ifs <;> linarith
  calc mwe_H m s d i ≤ mwe_H m s d (i + r) + ∑ k ∈ Finset.range r, mwe_X m s d (i + k) := htel
    _ ≤ mwe_T low m s d (i + r) + ∑ k ∈ Finset.range r, mwe_T low m s d (i + k) :=
        add_le_add h1 (Finset.sum_le_sum h2)
    _ = ∑ k ∈ Finset.range (r + 1), mwe_T low m s d (i + k) := by
        rw [Finset.sum_range_succ]; ring
    _ ≤ ∑ k ∈ Finset.range m, mwe_T low m s d (i + k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => hT _)

/-- Pathwise: the packing is covered by the charges of the first `n` starts. -/
lemma mwe_packing_le (low : ℕ → Prop) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (d : ℕ → ℝ)
    (hd : ∀ t, 0 ≤ d t) (hlow : ∀ t, d t < s → low t) (hfin : ∀ t, ∃ L, ¬ low (t + L))
    (n : ℕ) : packing m n d (fun _ => s) ≤ ∑ c ∈ Finset.range n, mwe_T low m s d c := by
  classical
  have hT : ∀ c, 0 ≤ mwe_T low m s d c := mwe_T_nonneg low m s d
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  · rintro x ⟨J, hJ, rfl⟩
    have hdisj : (J : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico i (i + m)) := by
      intro i hi i' hi' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht ht'
      rw [Finset.mem_Ico] at ht ht'
      rcases lt_or_gt_of_ne hne with h | h
      · have := hJ.2 i hi i' hi' h; omega
      · have := hJ.2 i' hi' i hi h; omega
    calc ∑ i ∈ J, windowSurplus m d (fun _ => s) i
        ≤ ∑ i ∈ J, ∑ k ∈ Finset.range m, mwe_T low m s d (i + k) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact (le_max_right 0 _).trans (mwe_window low m hm s d hd hlow hfin i)
      _ = ∑ i ∈ J, ∑ c ∈ Finset.Ico i (i + m), mwe_T low m s d c := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_Ico_eq_sum_range, show i + m - i = m by omega]
      _ = ∑ c ∈ J.biUnion (fun i => Finset.Ico i (i + m)), mwe_T low m s d c := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ ∑ c ∈ Finset.range n, mwe_T low m s d c := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht
            rw [Finset.mem_biUnion] at ht
            obtain ⟨i, hi, ht⟩ := ht
            rw [Finset.mem_Ico] at ht
            have := hJ.1 i hi
            rw [Finset.mem_range]
            omega
          · intro t _ _
            exact hT t

/-- The gain from moving a window back by one date. -/
noncomputable def mwe_K (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (c : ℕ) : ℝ :=
  max 0 (∑ l ∈ Finset.range m, d (c + 1 + l) - max 0 (s - d c))

/-- `Y_l = (X_{l} - (S - a)⁺)⁺` with `X_l = d_{c+1+l}`, `S = d_{c+1} + ⋯ + d_{c+m}`,
`a = (s - d_c)⁺`. -/
noncomputable def mwe_Y (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (c l : ℕ) : ℝ :=
  max 0 (d (c + 1 + l) - mwe_K m s d c)

lemma mwe_X_le_Y (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (c : ℕ) :
    mwe_X m s d c ≤ mwe_Y m s d c (m - 1) := by
  set S' := ∑ l ∈ Finset.range (m - 1), d (c + 1 + l) with hS'
  have e1 : ∑ j ∈ Finset.range m, d (c + j) = d c + S' := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', hS']
    simp only [add_zero, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by ring_nf)
  have e2 : ∑ j ∈ Finset.range m, d (c + 1 + j) = S' + d (c + m) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ, hS']
    simp only [Nat.add_sub_cancel]
    ring_nf
  have e3 : c + 1 + (m - 1) = c + m := by omega
  have hS0 : 0 ≤ S' := Finset.sum_nonneg (fun l _ => hd _)
  have hdc := hd c
  have hdm := hd (c + m)
  unfold mwe_X mwe_Y mwe_K mwe_H
  rw [e1, e3, e2]
  set a := max 0 (s - d c) with ha
  have hA : max 0 (s - (d c + S')) - max 0 (s - (S' + d (c + m))) ≤ d (c + m) := by
    have := le_max_right 0 (s - (S' + d (c + m)))
    have := le_max_left 0 (s - (S' + d (c + m)))
    rcases le_total 0 (s - (d c + S')) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hB : max 0 (s - (d c + S')) - max 0 (s - (S' + d (c + m))) ≤ max 0 (a - S') := by
    have h0 := le_max_left 0 (s - (S' + d (c + m)))
    have h1 : max 0 (s - (d c + S')) ≤ max 0 (a - S') :=
      max_le_max le_rfl (by have := le_max_right 0 (s - d c); linarith)
    linarith
  refine max_le (le_max_left _ _) ?_
  rcases le_total (S' + d (c + m) - a) 0 with h | h
  · rw [max_eq_left h, sub_zero]
    exact hA.trans (le_max_right _ _)
  · rw [max_eq_right h, show d (c + m) - (S' + d (c + m) - a) = a - S' by ring]
    exact hB

lemma mwe_pos_sum (x : ℕ → ℝ) (hx : ∀ l, 0 ≤ x l) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ∑ l ∈ Finset.range n, max 0 (x l - K) ≤ max 0 (∑ l ∈ Finset.range n, x l - K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ l ∈ Finset.range n, x l := Finset.sum_nonneg (fun l _ => hx l)
    have hxn := hx n
    refine (add_le_add_left ih _).trans ?_
    rcases le_total 0 (∑ l ∈ Finset.range n, x l - K) with h1 | h1 <;>
    rcases le_total 0 (x n - K) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, max_eq_right (by linarith)]; linarith
    · rw [max_eq_right h1, max_eq_left h2, max_eq_right (by linarith)]; linarith
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (by linarith)]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; simp

lemma mwe_sumY_le (m : ℕ) (s : ℝ) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (c : ℕ) :
    ∑ l ∈ Finset.range m, mwe_Y m s d c l ≤ max 0 (s - d c) := by
  unfold mwe_Y
  have hK : 0 ≤ mwe_K m s d c := le_max_left _ _
  refine (mwe_pos_sum (fun l => d (c + 1 + l)) (fun l => hd _) _ hK m).trans ?_
  unfold mwe_K
  set S := ∑ l ∈ Finset.range m, d (c + 1 + l)
  set a := max 0 (s - d c)
  have ha : 0 ≤ a := le_max_left _ _
  have hS : 0 ≤ S := Finset.sum_nonneg (fun l _ => hd _)
  rcases le_total (S - a) 0 with h | h
  · rw [max_eq_left h, sub_zero, max_eq_right hS]; linarith
  · rw [max_eq_right h, show S - (S - a) = a by ring, max_eq_right ha]
/-! ## The product space of demand and coin pairs -/

/-- The σ-algebra of the coordinates before `k`. -/
@[instance_reducible]
noncomputable def mwe_hd (k : ℕ) : MeasurableSpace (ℕ → ℝ × Bool) :=
  ⨆ t ∈ {t : ℕ | t < k}, MeasurableSpace.comap (fun ω : ℕ → ℝ × Bool => ω t) inferInstance

/-- The σ-algebra of the coordinates from `k` on. -/
@[instance_reducible]
noncomputable def mwe_tl (k : ℕ) : MeasurableSpace (ℕ → ℝ × Bool) :=
  ⨆ t ∈ {t : ℕ | k ≤ t}, MeasurableSpace.comap (fun ω : ℕ → ℝ × Bool => ω t) inferInstance

lemma mwe_hd_le (k : ℕ) : mwe_hd k ≤ (inferInstance : MeasurableSpace (ℕ → ℝ × Bool)) :=
  iSup₂_le (fun t _ => (measurable_pi_apply t).comap_le)

lemma mwe_tl_le (k : ℕ) : mwe_tl k ≤ (inferInstance : MeasurableSpace (ℕ → ℝ × Bool)) :=
  iSup₂_le (fun t _ => (measurable_pi_apply t).comap_le)

lemma mwe_indep (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (k : ℕ) :
    Indep (mwe_hd k) (mwe_tl k) (Measure.infinitePi (fun _ : ℕ => κ)) := by
  have hi : iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ × Bool) => ω t)
      (Measure.infinitePi (fun _ : ℕ => κ)) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  exact indep_iSup_of_disjoint (fun t => (measurable_pi_apply t).comap_le) hi.iIndep
    (Set.disjoint_left.2 (fun t h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2; omega))

lemma mwe_coord_hd (k t : ℕ) (ht : t < k) :
    Measurable[mwe_hd k] (fun ω : ℕ → ℝ × Bool => ω t) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun t (_ : t ∈ {t : ℕ | t < k}) =>
    MeasurableSpace.comap (fun ω : ℕ → ℝ × Bool => ω t) inferInstance) t ht)

lemma mwe_coord_tl (k t : ℕ) (ht : k ≤ t) :
    Measurable[mwe_tl k] (fun ω : ℕ → ℝ × Bool => ω t) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun t (_ : t ∈ {t : ℕ | k ≤ t}) =>
    MeasurableSpace.comap (fun ω : ℕ → ℝ × Bool => ω t) inferInstance) t ht)

/-- Keep the coordinates before `k`. -/
def mwe_cutH (k : ℕ) (ω : ℕ → ℝ × Bool) : ℕ → ℝ × Bool :=
  fun t => if t < k then ω t else (0, false)

/-- Keep the coordinates from `k` on. -/
def mwe_cutT (k : ℕ) (ω : ℕ → ℝ × Bool) : ℕ → ℝ × Bool :=
  fun t => if k ≤ t then ω t else (0, false)

lemma mwe_cutH_meas (k : ℕ) : Measurable[mwe_hd k] (mwe_cutH k) := by
  refine (@measurable_pi_iff _ _ _ (mwe_hd k) _ (mwe_cutH k)).mpr (fun t => ?_)
  unfold mwe_cutH
  by_cases ht : t < k
  · simp only [ht, if_true]; exact mwe_coord_hd k t ht
  · simp only [ht, if_false]; exact measurable_const

lemma mwe_cutT_meas (k : ℕ) : Measurable[mwe_tl k] (mwe_cutT k) := by
  refine (@measurable_pi_iff _ _ _ (mwe_tl k) _ (mwe_cutT k)).mpr (fun t => ?_)
  unfold mwe_cutT
  by_cases ht : k ≤ t
  · simp only [ht, if_true]; exact mwe_coord_tl k t ht
  · simp only [ht, if_false]; exact measurable_const

lemma mwe_meas_hd {β : Type*} [MeasurableSpace β] (k : ℕ) (f : (ℕ → ℝ × Bool) → β)
    (hf : Measurable f) (hinv : ∀ ω, f (mwe_cutH k ω) = f ω) : Measurable[mwe_hd k] f := by
  have e : f = f ∘ mwe_cutH k := by funext ω; exact (hinv ω).symm
  rw [e]
  exact hf.comp (mwe_cutH_meas k)

lemma mwe_mset_hd (k : ℕ) (E : Set (ℕ → ℝ × Bool)) (hE : MeasurableSet E)
    (hinv : ∀ ω, mwe_cutH k ω ∈ E ↔ ω ∈ E) : MeasurableSet[mwe_hd k] E := by
  have e : E = mwe_cutH k ⁻¹' E := by ext ω; exact (hinv ω).symm
  rw [e]
  exact mwe_cutH_meas k hE

lemma mwe_mset_tl (k : ℕ) (E : Set (ℕ → ℝ × Bool)) (hE : MeasurableSet E)
    (hinv : ∀ ω, mwe_cutT k ω ∈ E ↔ ω ∈ E) : MeasurableSet[mwe_tl k] E := by
  have e : E = mwe_cutT k ⁻¹' E := by ext ω; exact (hinv ω).symm
  rw [e]
  exact mwe_cutT_meas k hE

/-- Product formula for a head function and a tail event. -/
lemma mwe_prod (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (k : ℕ)
    (f : (ℕ → ℝ × Bool) → ℝ) (hf : Measurable[mwe_hd k] f)
    (E : Set (ℕ → ℝ × Bool)) (hE : MeasurableSet[mwe_tl k] E) :
    ∫ ω, E.indicator f ω ∂(Measure.infinitePi (fun _ : ℕ => κ)) =
      (∫ ω, f ω ∂(Measure.infinitePi (fun _ : ℕ => κ))) *
        ((Measure.infinitePi (fun _ : ℕ => κ)) E).toReal := by
  set Q := Measure.infinitePi (fun _ : ℕ => κ) with hQ
  have hfm : Measurable f := hf.mono (mwe_hd_le k) le_rfl
  have hEm : MeasurableSet E := mwe_tl_le k E hE
  set g : (ℕ → ℝ × Bool) → ℝ := E.indicator (fun _ => 1) with hg_def
  have hg : Measurable[mwe_tl k] g := measurable_const.indicator hE
  have hgm : Measurable g := measurable_const.indicator hEm
  have hind : IndepFun f g Q := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right (mwe_indep κ k) hg.comap_le)
      hf.comap_le
  have h := hind.integral_mul_eq_mul_integral hfm.aestronglyMeasurable hgm.aestronglyMeasurable
  have e1 : (f * g) = E.indicator f := by
    funext ω
    simp only [Pi.mul_apply, hg_def, Set.indicator]
    split_ifs <;> simp
  have e2 : ∫ ω, g ω ∂Q = (Q E).toReal := by
    rw [hg_def, integral_indicator_const _ hEm]
    simp [measureReal_def]
  rw [← e1, h, e2]

/-! ## Boxes and runs of low dates -/

/-- The `n` dates from `k` on are low. -/
def mwe_allS (L : Set (ℝ × Bool)) (k n : ℕ) : Set (ℕ → ℝ × Bool) :=
  {ω | ∀ j < n, ω (k + j) ∈ L}

lemma mwe_allS_eq (L : Set (ℝ × Bool)) (k n : ℕ) :
    mwe_allS L k n = Set.pi (↑(Finset.Ico k (k + n))) (fun _ => L) := by
  ext ω
  simp only [mwe_allS, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_Ico, Set.mem_Ico]
  constructor
  · intro h i hi
    have := h (i - k) (by omega)
    rwa [show k + (i - k) = i by omega] at this
  · intro h j hj
    exact h (k + j) ⟨by omega, by omega⟩

lemma mwe_allS_meas (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (k n : ℕ) :
    MeasurableSet (mwe_allS L k n) := by
  rw [mwe_allS_eq]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => hL)

lemma mwe_allS_prob (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (k n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => κ)) (mwe_allS L k n) = κ L ^ n := by
  rw [mwe_allS_eq, Measure.infinitePi_pi _ (fun _ _ => hL), Finset.prod_const, Nat.card_Ico,
    Nat.add_sub_cancel_left]

lemma mwe_allS_hd (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (k n K : ℕ) (hK : k + n ≤ K) :
    MeasurableSet[mwe_hd K] (mwe_allS L k n) := by
  refine mwe_mset_hd K _ (mwe_allS_meas L hL k n) (fun ω => ?_)
  simp only [mwe_allS, Set.mem_ofPred_eq, mwe_cutH]
  refine forall_congr' (fun j => imp_congr_right (fun hj => ?_))
  rw [if_pos (by omega)]

lemma mwe_allS_tl (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (k n K : ℕ) (hK : K ≤ k) :
    MeasurableSet[mwe_tl K] (mwe_allS L k n) := by
  refine mwe_mset_tl K _ (mwe_allS_meas L hL k n) (fun ω => ?_)
  simp only [mwe_allS, Set.mem_ofPred_eq, mwe_cutT]
  refine forall_congr' (fun j => imp_congr_right (fun hj => ?_))
  rw [if_pos (by omega)]

/-- The run of low dates from `k` has length exactly `n`. -/
def mwe_RS (L : Set (ℝ × Bool)) (k n : ℕ) : Set (ℕ → ℝ × Bool) :=
  mwe_allS L k n ∩ {ω | ω (k + n) ∉ L}

/-- The run of low dates from `k` has length in `r + mℕ`. -/
def mwe_runS (L : Set (ℝ × Bool)) (m k r : ℕ) : Set (ℕ → ℝ × Bool) :=
  {ω | mwe_run (fun t => ω t ∈ L) m k r}

lemma mwe_runS_eq (L : Set (ℝ × Bool)) (m k r : ℕ) :
    mwe_runS L m k r = ⋃ q : ℕ, mwe_RS L k (q * m + r) := by
  ext ω
  simp [mwe_runS, mwe_run, mwe_RS, mwe_allS]

lemma mwe_RS_meas (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (k n : ℕ) :
    MeasurableSet (mwe_RS L k n) := by
  have e : {ω : ℕ → ℝ × Bool | ω (k + n) ∉ L} = (fun ω => ω (k + n)) ⁻¹' Lᶜ := rfl
  rw [mwe_RS, e]
  exact (mwe_allS_meas L hL k n).inter (measurable_pi_apply (k + n) hL.compl)

lemma mwe_runS_meas (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (m k r : ℕ) :
    MeasurableSet (mwe_runS L m k r) := by
  rw [mwe_runS_eq]
  exact MeasurableSet.iUnion (fun q => mwe_RS_meas L hL k _)

lemma mwe_runS_tl (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (m k r : ℕ) :
    MeasurableSet[mwe_tl k] (mwe_runS L m k r) := by
  refine mwe_mset_tl k _ (mwe_runS_meas L hL m k r) (fun ω => ?_)
  simp only [mwe_runS, Set.mem_ofPred_eq, mwe_run, mwe_cutT]
  simp

lemma mwe_RS_prob (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (k n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => κ)) (mwe_RS L k n) = κ L ^ n * κ Lᶜ := by
  set Q := Measure.infinitePi (fun _ : ℕ => κ)
  have hA := mwe_allS_hd L hL k n (k + n) le_rfl
  have hB : MeasurableSet[mwe_tl (k + n)] {ω : ℕ → ℝ × Bool | ω (k + n) ∉ L} :=
    mwe_coord_tl (k + n) (k + n) le_rfl hL.compl
  rw [mwe_RS, (Indep_iff _ _ _).1 (mwe_indep κ (k + n)) _ _ hA hB, mwe_allS_prob κ L hL]
  congr 1
  have := Measure.infinitePi_map_eval (fun _ : ℕ => κ) (k + n)
  have e : {ω : ℕ → ℝ × Bool | ω (k + n) ∉ L} = (fun ω => ω (k + n)) ⁻¹' Lᶜ := rfl
  rw [e, ← Measure.map_apply (measurable_pi_apply (k + n)) hL.compl, this]

lemma mwe_RS_disj (L : Set (ℝ × Bool)) (m : ℕ) (hm : 1 ≤ m) (k r : ℕ) :
    Pairwise (Function.onFun Disjoint (fun q : ℕ => mwe_RS L k (q * m + r))) := by
  intro q q' hqq'
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hqq' with h | h
  · have := Nat.mul_le_mul_right m (show q + 1 ≤ q' by omega)
    rw [add_mul, one_mul] at this
    exact h1.2 (h2.1 (q * m + r) (by omega))
  · have := Nat.mul_le_mul_right m (show q' + 1 ≤ q by omega)
    rw [add_mul, one_mul] at this
    exact h2.2 (h1.1 (q' * m + r) (by omega))

lemma mwe_runS_prob (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hκL : κ L = ENNReal.ofReal ρ) (m : ℕ) (hm : 1 ≤ m) (k r : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ => κ)) (mwe_runS L m k r)).toReal
      = ρ ^ r * ((1 - ρ) / (1 - ρ ^ m)) := by
  have hc : κ Lᶜ = ENNReal.ofReal (1 - ρ) := by
    rw [prob_compl_eq_one_sub hL, hκL, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hρ0]
  rw [mwe_runS_eq, measure_iUnion (mwe_RS_disj L m hm k r) (fun q => mwe_RS_meas L hL k _)]
  simp_rw [mwe_RS_prob κ L hL, hκL, hc]
  rw [ENNReal.tsum_toReal_eq (fun q => ENNReal.mul_ne_top (ENNReal.pow_ne_top
    ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ0,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - ρ)]
  have hρm : ρ ^ m < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have e : ∀ q : ℕ, ρ ^ (q * m + r) * (1 - ρ) = (ρ ^ r * (1 - ρ)) * (ρ ^ m) ^ q := by
    intro q
    rw [pow_add, ← pow_mul, mul_comm m q]
    ring
  simp_rw [e]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hρ0 m) hρm]
  have : (1 : ℝ) - ρ ^ m ≠ 0 := by linarith
  field_simp

/-! ## Almost sure facts -/

lemma mwe_marg (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (μ : Measure ℝ)
    (hκ : κ.map Prod.fst = μ) (t : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => κ)).map (fun ω => (ω t).1) = μ := by
  have e : (fun ω : ℕ → ℝ × Bool => (ω t).1) = Prod.fst ∘ (fun ω => ω t) := rfl
  rw [e, ← Measure.map_map measurable_fst (measurable_pi_apply t),
    Measure.infinitePi_map_eval, hκ]

lemma mwe_ae_nonneg (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (μ : Measure ℝ)
    (hκ : κ.map Prod.fst = μ) (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => κ)), ∀ t, 0 ≤ (ω t).1 := by
  rw [ae_all_iff]
  intro t
  have hm : Measurable (fun ω : ℕ → ℝ × Bool => (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have h1 := Measure.map_apply (μ := Measure.infinitePi (fun _ : ℕ => κ)) hm
    (measurableSet_Iio (a := (0 : ℝ)))
  rw [mwe_marg κ μ hκ t, hμ] at h1
  rw [ae_iff]
  have hset : {ω : ℕ → ℝ × Bool | ¬ 0 ≤ (ω t).1} = (fun ω => (ω t).1) ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1.symm

lemma mwe_ae_fin (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hκL : κ L = ENNReal.ofReal ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => κ)), ∀ t, ∃ n, ω (t + n) ∉ L := by
  set Q := Measure.infinitePi (fun _ : ℕ => κ)
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  set E := {ω : ℕ → ℝ × Bool | ¬ ∃ n, ω (t + n) ∉ L}
  have hle : ∀ N : ℕ, (Q E).toReal ≤ ρ ^ N := by
    intro N
    have h1 : Q E ≤ Q (mwe_allS L t N) := by
      apply measure_mono
      intro ω hω j _
      simp only [E, Set.mem_ofPred_eq, not_exists, not_not] at hω
      exact hω j
    rw [mwe_allS_prob κ L hL, hκL, ← ENNReal.ofReal_pow hρ0] at h1
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ0 N) h1
  have h0 : (Q E).toReal ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1) hle
  have h0' : (Q E).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
  rcases (ENNReal.toReal_eq_zero_iff _).1 h0' with h | h
  · exact h
  · exact absurd h (measure_ne_top Q E)

/-! ## Exchangeability -/

lemma mwe_perm_map (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (e : ℕ ≃ ℕ) :
    (Measure.infinitePi (fun _ : ℕ => κ)).map (fun ω t => ω (e t))
      = Measure.infinitePi (fun _ : ℕ => κ) := by
  have hm : Measurable (fun (ω : ℕ → ℝ × Bool) t => ω (e t)) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (e t))
  refine Measure.eq_infinitePi _ (fun s T hT => ?_)
  rw [Measure.map_apply hm (MeasurableSet.pi (Finset.countable_toSet s) (fun i _ => hT i))]
  have hpre : (fun (ω : ℕ → ℝ × Bool) t => ω (e t)) ⁻¹' (Set.pi ↑s T)
      = Set.pi ↑(s.map e.toEmbedding) (fun j => T (e.symm j)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map_equiv]
    constructor
    · intro h j hj
      have := h (e.symm j) hj
      rwa [Equiv.apply_symm_apply] at this
    · intro h i hi
      have := h (e i) (by rwa [Equiv.symm_apply_apply])
      rwa [Equiv.symm_apply_apply] at this
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ => hT _), Finset.prod_map]
  simp

lemma mwe_perm_int (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (e : ℕ ≃ ℕ)
    (G : (ℕ → ℝ × Bool) → ℝ) (hG : Measurable G) :
    ∫ ω, G (fun t => ω (e t)) ∂(Measure.infinitePi (fun _ : ℕ => κ))
      = ∫ ω, G ω ∂(Measure.infinitePi (fun _ : ℕ => κ)) := by
  have hm : Measurable (fun (ω : ℕ → ℝ × Bool) t => ω (e t)) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (e t))
  conv_rhs => rw [← mwe_perm_map κ e]
  rw [integral_map hm.aemeasurable hG.aestronglyMeasurable]

/-! ## Laws of demand blocks -/

theorem mwe_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

theorem mwe_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (mwe_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

lemma mwe_hd_mono (a b : ℕ) (hab : a ≤ b) : mwe_hd a ≤ mwe_hd b :=
  iSup₂_le (fun t ht => le_iSup₂ (f := fun t (_ : t ∈ {t : ℕ | t < b}) =>
    MeasurableSpace.comap (fun ω : ℕ → ℝ × Bool => ω t) inferInstance) t
    (by simp only [Set.mem_ofPred_eq] at ht ⊢; omega))

/-- In the product space, the demands of dates `k, …, k + L - 1` have law `μ^L`. -/
lemma mwe_law_Q (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hκ : κ.map Prod.fst = μ) (k L : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => κ)).map (fun ω (i : Fin L) => (ω (k + i)).1)
      = Measure.pi (fun _ : Fin L => μ) :=
  mwe_law_pi (Measure.infinitePi (fun _ : ℕ => κ)) μ (fun n => mwe_hd (k + n))
    (fun a b hab => mwe_hd_mono _ _ (by omega)) (fun n ω => (ω (k + n)).1)
    (fun n => measurable_fst.comp (mwe_coord_hd (k + (n + 1)) (k + n) (by omega)))
    (fun n => mwe_hd_le _)
    (fun n => indep_of_indep_of_le_left (mwe_indep κ (k + n)).symm
      (measurable_fst.comp (mwe_coord_tl (k + n) (k + n) le_rfl)).comap_le)
    (fun n => mwe_marg κ μ hκ (k + n)) L

lemma mwe_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- In every environment, the demands of dates `k, …, k + L - 1` have law `μ^L`. -/
lemma mwe_law_S {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  mwe_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

/-! ## Packing values -/

theorem mwe_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

theorem mwe_packing_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k)) (s : ℝ) (n : ℕ) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      exact (ih _ (by omega)).max ((ih _ (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ (fun j _ => hD _))))

theorem mwe_packing_congr (m n : ℕ) (d d' y : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have hW : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold windowSurplus
    congr 1
    refine Finset.sum_congr rfl (fun j hj => hd _ ?_)
    have h1 := hJ.1 i hi
    have h2 := Finset.mem_range.1 hj
    omega
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, hW J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (hW J hJ).symm⟩

/-- `E P_L(s)` computed from the law `μ^L` of the first `L` demands. -/
theorem mwe_E_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (μ : Measure ℝ)
    (D : ℕ → Ω → ℝ) (hDm : ∀ n, Measurable (D n)) (L : ℕ)
    (hlaw : P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ))
    (m : ℕ) (hm : 1 ≤ m) (s : ℝ) :
    ∫ ω, packing m L (fun k => D k ω) (fun _ => s) ∂P =
      ∫ x, packing m L (fun k => if h : k < L then x ⟨k, h⟩ else 0) (fun _ => s)
        ∂(Measure.pi (fun _ : Fin L => μ)) := by
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  have hFm : Measurable (fun x : Fin L → ℝ =>
      packing m L (fun k => if h : k < L then x ⟨k, h⟩ else 0) (fun _ => s)) :=
    mwe_packing_meas m hm (fun k (x : Fin L → ℝ) => if h : k < L then x ⟨k, h⟩ else 0)
      (fun k => by
        by_cases hk : k < L
        · simp only [hk, dite_true]; exact measurable_pi_apply _
        · simp only [hk, dite_false]; exact measurable_const) s L
  rw [← hlaw, integral_map hV.aemeasurable hFm.aestronglyMeasurable]
  congr 1
  funext ω
  apply mwe_packing_congr
  intro k hk
  rw [dif_pos hk]

/-- `E (s - D_c - ⋯ - D_{c+m-1})⁺` from the law of the block. -/
theorem mwe_E_H {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (μ : Measure ℝ)
    (D : ℕ → Ω → ℝ) (hDm : ∀ n, Measurable (D n)) (c m : ℕ)
    (hlaw : P.map (fun ω (i : Fin m) => D (c + i) ω) = Measure.pi (fun _ : Fin m => μ))
    (s : ℝ) :
    ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, D (c + j) ω) ∂P =
      ∫ x, max 0 (s - ∑ j : Fin m, x j) ∂(Measure.pi (fun _ : Fin m => μ)) := by
  have hV : Measurable (fun ω (i : Fin m) => D (c + i) ω) :=
    measurable_pi_lambda _ (fun i => hDm _)
  have hFm : Measurable (fun x : Fin m → ℝ => max 0 (s - ∑ j : Fin m, x j)) :=
    measurable_const.max (measurable_const.sub
      (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))
  rw [← hlaw, integral_map hV.aemeasurable hFm.aestronglyMeasurable]
  congr 1
  funext ω
  rw [Fin.sum_univ_eq_sum_range (fun j => D (c + j) ω) m]

/-! ## Expectations of the charges in the product space -/

lemma mwe_ind_congr {X : Type*} {E : Set X} {f g : X → ℝ} {x y : X} (hE : x ∈ E ↔ y ∈ E)
    (hf : f x = g y) : E.indicator f x = E.indicator g y := by
  by_cases h : y ∈ E
  · rw [Set.indicator_of_mem (hE.2 h), Set.indicator_of_mem h, hf]
  · rw [Set.indicator_of_notMem (fun h' => h (hE.1 h')), Set.indicator_of_notMem h]

lemma mwe_ite_ind {X : Type*} (A B : Set X) (F : X → ℝ) (ω : X) (P Q : Prop)
    {_ : Decidable (P ∧ Q)} (hP : P ↔ ω ∈ A) (hQ : Q ↔ ω ∈ B) :
    (if P ∧ Q then F ω else 0) = B.indicator (A.indicator F) ω := by
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [Set.indicator, hA, hB, hP, hQ]

lemma mwe_allS_congr (L : Set (ℝ × Bool)) (k n : ℕ) (ω ω' : ℕ → ℝ × Bool)
    (h : ∀ j < n, ω (k + j) = ω' (k + j)) : ω ∈ mwe_allS L k n ↔ ω' ∈ mwe_allS L k n := by
  simp only [mwe_allS, Set.mem_ofPred_eq]
  exact forall_congr' (fun j => imp_congr_right (fun hj => by rw [h j hj]))

lemma mwe_H_congr (m : ℕ) (s : ℝ) (d d' : ℕ → ℝ) (c : ℕ) (h : ∀ j < m, d (c + j) = d' (c + j)) :
    mwe_H m s d c = mwe_H m s d' c := by
  unfold mwe_H
  rw [Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.1 hj))]

lemma mwe_X_congr (m : ℕ) (s : ℝ) (d d' : ℕ → ℝ) (c : ℕ)
    (h : ∀ j < m + 1, d (c + j) = d' (c + j)) : mwe_X m s d c = mwe_X m s d' c := by
  unfold mwe_X
  rw [mwe_H_congr m s d d' c (fun j hj => h j (by omega)),
    mwe_H_congr m s d d' (c + 1) (fun j hj => by
      have := h (1 + j) (by omega); rwa [← add_assoc] at this)]

lemma mwe_d_meas (t : ℕ) : Measurable (fun ω : ℕ → ℝ × Bool => (ω t).1) :=
  measurable_fst.comp (measurable_pi_apply t)

lemma mwe_H_meas (m : ℕ) (s : ℝ) (c : ℕ) :
    Measurable (fun ω : ℕ → ℝ × Bool => mwe_H m s (fun t => (ω t).1) c) := by
  unfold mwe_H
  exact measurable_const.max (measurable_const.sub
    (Finset.measurable_sum _ (fun j _ => mwe_d_meas _)))

lemma mwe_X_meas (m : ℕ) (s : ℝ) (c : ℕ) :
    Measurable (fun ω : ℕ → ℝ × Bool => mwe_X m s (fun t => (ω t).1) c) := by
  unfold mwe_X
  exact measurable_const.max ((mwe_H_meas m s c).sub (mwe_H_meas m s (c + 1)))

lemma mwe_Y_meas (m : ℕ) (s : ℝ) (c l : ℕ) :
    Measurable (fun ω : ℕ → ℝ × Bool => mwe_Y m s (fun t => (ω t).1) c l) := by
  unfold mwe_Y mwe_K
  exact measurable_const.max ((mwe_d_meas _).sub (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => mwe_d_meas _)).sub
      (measurable_const.max (measurable_const.sub (mwe_d_meas _))))))

lemma mwe_a_meas (s : ℝ) (c : ℕ) :
    Measurable (fun ω : ℕ → ℝ × Bool => max 0 (s - (ω c).1)) :=
  measurable_const.max (measurable_const.sub (mwe_d_meas c))

lemma mwe_int_bdd (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ]
    (f : (ℕ → ℝ × Bool) → ℝ) (hf : Measurable f) (C : ℝ)
    (h : ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => κ)), 0 ≤ f ω ∧ f ω ≤ C) :
    Integrable f (Measure.infinitePi (fun _ : ℕ => κ)) := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

lemma mwe_H_bdd (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (c : ℕ) :
    0 ≤ mwe_H m s d c ∧ mwe_H m s d c ≤ s := by
  refine ⟨mwe_H_nonneg m s d c, max_le hs ?_⟩
  have : 0 ≤ ∑ j ∈ Finset.range m, d (c + j) := Finset.sum_nonneg (fun j _ => hd _)
  linarith

lemma mwe_X_bdd (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (c : ℕ) :
    0 ≤ mwe_X m s d c ∧ mwe_X m s d c ≤ s := by
  refine ⟨mwe_X_nonneg m s d c, max_le hs ?_⟩
  have h1 := mwe_H_bdd m s hs d hd c
  have h2 := mwe_H_nonneg m s d (c + 1)
  linarith [h1.2]

lemma mwe_Y_bdd (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (c l : ℕ)
    (hl : l < m) : 0 ≤ mwe_Y m s d c l ∧ mwe_Y m s d c l ≤ s := by
  refine ⟨le_max_left _ _, ?_⟩
  have h1 : mwe_Y m s d c l ≤ ∑ l' ∈ Finset.range m, mwe_Y m s d c l' :=
    Finset.single_le_sum (f := fun l' => mwe_Y m s d c l') (fun l' _ => le_max_left _ _)
      (Finset.mem_range.2 hl)
  have h2 := mwe_sumY_le m s d hd c
  have h3 : max 0 (s - d c) ≤ s := max_le hs (by linarith [hd c])
  linarith

/-- Splitting the charge into its selected and unselected parts. -/
lemma mwe_T_split (L : Set (ℝ × Bool)) (m : ℕ) (s : ℝ) (c : ℕ) (ω : ℕ → ℝ × Bool) :
    mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c =
      (mwe_runS L m (c + m) 0).indicator ((mwe_allS L c m).indicator
          (fun ω => mwe_H m s (fun t => (ω t).1) c)) ω +
      (mwe_runS L m (c + m + 1) (m - 1))ᶜ.indicator ((mwe_allS L c (m + 1)).indicator
          (fun ω => mwe_X m s (fun t => (ω t).1) c)) ω := by
  unfold mwe_T mwe_sel mwe_uns
  congr 1
  · exact mwe_ite_ind (mwe_allS L c m) (mwe_runS L m (c + m) 0)
      (fun ω => mwe_H m s (fun t => (ω t).1) c) ω (∀ j < m, (fun t => ω t ∈ L) (c + j))
      (mwe_run (fun t => ω t ∈ L) m (c + m) 0) Iff.rfl Iff.rfl
  · exact mwe_ite_ind (mwe_allS L c (m + 1)) (mwe_runS L m (c + m + 1) (m - 1))ᶜ
      (fun ω => mwe_X m s (fun t => (ω t).1) c) ω (∀ j < m + 1, (fun t => ω t ∈ L) (c + j))
      (¬ mwe_run (fun t => ω t ∈ L) m (c + m + 1) (m - 1)) Iff.rfl Iff.rfl

/-- Selected part: `E[1{sel} H_c] = E[1{all low} H_c] λ`. -/
lemma mwe_E_sel (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hκL : κ L = ENNReal.ofReal ρ)
    (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (c : ℕ) :
    ∫ ω, (mwe_runS L m (c + m) 0).indicator ((mwe_allS L c m).indicator
          (fun ω => mwe_H m s (fun t => (ω t).1) c)) ω ∂(Measure.infinitePi (fun _ : ℕ => κ))
      = (∫ ω, (mwe_allS L c m).indicator (fun ω => mwe_H m s (fun t => (ω t).1) c) ω
          ∂(Measure.infinitePi (fun _ : ℕ => κ))) * ((1 - ρ) / (1 - ρ ^ m)) := by
  have hf : Measurable[mwe_hd (c + m)] ((mwe_allS L c m).indicator
      (fun ω : ℕ → ℝ × Bool => mwe_H m s (fun t => (ω t).1) c)) := by
    refine mwe_meas_hd (c + m) _ ((mwe_H_meas m s c).indicator (mwe_allS_meas L hL c m))
      (fun ω => mwe_ind_congr ?_ ?_)
    · exact mwe_allS_congr L c m _ _ (fun j hj => if_pos (by omega))
    · exact mwe_H_congr m s _ _ c (fun j hj => by
        show (mwe_cutH (c + m) ω (c + j)).1 = (ω (c + j)).1
        rw [mwe_cutH, if_pos (by omega)])
  rw [mwe_prod κ (c + m) _ hf _ (mwe_runS_tl L hL m (c + m) 0),
    mwe_runS_prob κ L hL ρ hρ0 hρ1 hκL m hm, pow_zero, one_mul]

/-- Unselected part: `E[1{uns} X_c] = E[1{m + 1 low} X_c] (1 - ρ^{m-1} λ)`. -/
lemma mwe_E_uns (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hκL : κ L = ENNReal.ofReal ρ)
    (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (c : ℕ) :
    ∫ ω, (mwe_runS L m (c + m + 1) (m - 1))ᶜ.indicator ((mwe_allS L c (m + 1)).indicator
          (fun ω => mwe_X m s (fun t => (ω t).1) c)) ω ∂(Measure.infinitePi (fun _ : ℕ => κ))
      = (∫ ω, (mwe_allS L c (m + 1)).indicator (fun ω => mwe_X m s (fun t => (ω t).1) c) ω
          ∂(Measure.infinitePi (fun _ : ℕ => κ))) *
          (1 - ρ ^ (m - 1) * ((1 - ρ) / (1 - ρ ^ m))) := by
  have hf : Measurable[mwe_hd (c + m + 1)] ((mwe_allS L c (m + 1)).indicator
      (fun ω : ℕ → ℝ × Bool => mwe_X m s (fun t => (ω t).1) c)) := by
    refine mwe_meas_hd (c + m + 1) _
      ((mwe_X_meas m s c).indicator (mwe_allS_meas L hL c (m + 1)))
      (fun ω => mwe_ind_congr ?_ ?_)
    · exact mwe_allS_congr L c (m + 1) _ _ (fun j hj => if_pos (by omega))
    · exact mwe_X_congr m s _ _ c (fun j hj => by
        show (mwe_cutH (c + m + 1) ω (c + j)).1 = (ω (c + j)).1
        rw [mwe_cutH, if_pos (by omega)])
  rw [mwe_prod κ (c + m + 1) _ hf _ (mwe_runS_tl L hL m (c + m + 1) (m - 1)).compl]
  congr 1
  rw [prob_compl_eq_one_sub (mwe_runS_meas L hL m (c + m + 1) (m - 1)),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    mwe_runS_prob κ L hL ρ hρ0 hρ1 hκL m hm]

/-- `E[1{c, …, c + m low} (s - D_c)⁺] = ρ^m E(s - D)⁺`. -/
lemma mwe_E_a (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (μ : Measure ℝ)
    (hκ : κ.map Prod.fst = μ) (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hκL : κ L = ENNReal.ofReal ρ) (s : ℝ)
    (hLs : ∀ x : ℝ × Bool, x.1 < s → x ∈ L) (m c : ℕ) :
    ∫ ω, (mwe_allS L c (m + 1)).indicator (fun ω => max 0 (s - (ω c).1)) ω
        ∂(Measure.infinitePi (fun _ : ℕ => κ))
      = (∫ y, max 0 (s - y) ∂μ) * ρ ^ m := by
  set Q := Measure.infinitePi (fun _ : ℕ => κ)
  have hpt : ∀ ω, (mwe_allS L c (m + 1)).indicator (fun ω => max 0 (s - (ω c).1)) ω
      = (mwe_allS L (c + 1) m).indicator (fun ω => max 0 (s - (ω c).1)) ω := by
    intro ω
    have hsub : ω ∈ mwe_allS L c (m + 1) → ω ∈ mwe_allS L (c + 1) m := by
      intro h j hj
      have := h (1 + j) (by omega)
      rwa [← add_assoc] at this
    by_cases h2 : ω ∈ mwe_allS L (c + 1) m
    · by_cases hc : ω c ∈ L
      · have h1 : ω ∈ mwe_allS L c (m + 1) := by
          intro j hj
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simpa using hc
          · have := h2 (j - 1) (by omega)
            rwa [show c + 1 + (j - 1) = c + j by omega] at this
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : ω ∉ mwe_allS L c (m + 1) := fun h => hc (by simpa using h 0 (by omega))
        have ha : max 0 (s - (ω c).1) = 0 := by
          apply max_eq_left
          by_contra hcon
          exact hc (hLs _ (by linarith))
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, ha]
    · rw [Set.indicator_of_notMem (fun h => h2 (hsub h)), Set.indicator_of_notMem h2]
  simp_rw [hpt]
  have hf : Measurable[mwe_hd (c + 1)] (fun ω : ℕ → ℝ × Bool => max 0 (s - (ω c).1)) :=
    measurable_const.max (measurable_const.sub
      (measurable_fst.comp (mwe_coord_hd (c + 1) c (by omega))))
  rw [mwe_prod κ (c + 1) _ hf _ (mwe_allS_tl L hL (c + 1) m (c + 1) le_rfl),
    mwe_allS_prob κ L hL, hκL, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ0]
  congr 1
  have hg : Measurable (fun y : ℝ => max 0 (s - y)) :=
    measurable_const.max (measurable_const.sub measurable_id)
  rw [← mwe_marg κ μ hκ c, integral_map (mwe_d_meas c).aemeasurable hg.aestronglyMeasurable]

lemma mwe_sum_swap (f : ℕ → ℝ) (c m l : ℕ) (hl : l < m) :
    ∑ j ∈ Finset.range m, f (Equiv.swap (c + 1 + l) (c + m) (c + 1 + j))
      = ∑ j ∈ Finset.range m, f (c + 1 + j) := by
  have h1 : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range m, g (c + 1 + j)
      = ∑ t ∈ Finset.Ico (c + 1) (c + 1 + m), g t := by
    intro g
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [h1 (fun t => f (Equiv.swap (c + 1 + l) (c + m) t)), h1 f]
  refine Equiv.Perm.sum_comp _ _ _ (fun a ha => ?_)
  simp only [Set.mem_ofPred_eq] at ha
  by_contra hcon
  rw [Finset.coe_Ico, Set.mem_Ico] at hcon
  exact ha (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))

lemma mwe_allS_swap (L : Set (ℝ × Bool)) (c m l : ℕ) (hl : l < m) (ω : ℕ → ℝ × Bool) :
    (fun t => ω (Equiv.swap (c + 1 + l) (c + m) t)) ∈ mwe_allS L c (m + 1)
      ↔ ω ∈ mwe_allS L c (m + 1) := by
  set e := Equiv.swap (c + 1 + l) (c + m) with he_def
  have he : ∀ j < m + 1, ∃ j' < m + 1, e (c + j) = c + j' := by
    intro j hj
    rw [he_def, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact ⟨m, by omega, rfl⟩
    · exact ⟨1 + l, by omega, by omega⟩
    · exact ⟨j, hj, rfl⟩
  simp only [mwe_allS, Set.mem_ofPred_eq]
  constructor
  · intro h j hj
    obtain ⟨j', hj', he'⟩ := he j hj
    have := h j' hj'
    have e2 : e (c + j') = c + j := by
      rw [← he', he_def, Equiv.swap_apply_self]
    rwa [e2] at this
  · intro h j hj
    obtain ⟨j', hj', he'⟩ := he j hj
    rw [he']
    exact h j' hj'

/-- Exchangeability: all `E[1{all low} Y_l]`, `l < m`, are equal. -/
lemma mwe_E_Y_eq (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (c l : ℕ) (hl : l < m) :
    ∫ ω, (mwe_allS L c (m + 1)).indicator (fun ω => mwe_Y m s (fun t => (ω t).1) c l) ω
        ∂(Measure.infinitePi (fun _ : ℕ => κ))
      = ∫ ω, (mwe_allS L c (m + 1)).indicator
          (fun ω => mwe_Y m s (fun t => (ω t).1) c (m - 1)) ω
        ∂(Measure.infinitePi (fun _ : ℕ => κ)) := by
  have hG : Measurable ((mwe_allS L c (m + 1)).indicator
      (fun ω : ℕ → ℝ × Bool => mwe_Y m s (fun t => (ω t).1) c (m - 1))) :=
    (mwe_Y_meas m s c (m - 1)).indicator (mwe_allS_meas L hL c (m + 1))
  rw [← mwe_perm_int κ (Equiv.swap (c + 1 + l) (c + m)) _ hG]
  congr 1
  funext ω
  refine mwe_ind_congr (mwe_allS_swap L c m l hl ω).symm ?_
  have hc : Equiv.swap (c + 1 + l) (c + m) c = c :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hm' : Equiv.swap (c + 1 + l) (c + m) (c + 1 + (m - 1)) = c + 1 + l := by
    rw [show c + 1 + (m - 1) = c + m by omega, Equiv.swap_apply_right]
  have hsum := mwe_sum_swap (fun t => (ω t).1) c m l hl
  simp only [mwe_Y, mwe_K]
  rw [hc, hm', hsum]

/-! ## Bounds on the expected charges -/

/-- `m E[1{all low} Y_{m-1}] = Σ_l E[1{all low} Y_l] ≤ E[1{all low} (s - D_c)⁺] = ρ^m E(s - D)⁺`. -/
lemma mwe_E_Y (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (μ : Measure ℝ)
    (hκ : κ.map Prod.fst = μ) (hμ : μ (Set.Iio 0) = 0) (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hκL : κ L = ENNReal.ofReal ρ) (s : ℝ)
    (hs : 0 ≤ s) (hLs : ∀ x : ℝ × Bool, x.1 < s → x ∈ L) (m : ℕ) (hm : 1 ≤ m) (c : ℕ) :
    (m : ℝ) * ∫ ω, (mwe_allS L c (m + 1)).indicator
        (fun ω => mwe_Y m s (fun t => (ω t).1) c (m - 1)) ω
        ∂(Measure.infinitePi (fun _ : ℕ => κ))
      ≤ (∫ y, max 0 (s - y) ∂μ) * ρ ^ m := by
  set Q := Measure.infinitePi (fun _ : ℕ => κ)
  have hnn := mwe_ae_nonneg κ μ hκ hμ
  have hYi : ∀ l < m, Integrable (fun ω : ℕ → ℝ × Bool => mwe_Y m s (fun t => (ω t).1) c l) Q :=
    fun l hl => mwe_int_bdd κ _ (mwe_Y_meas m s c l) s (by
      filter_upwards [hnn] with ω hω
      exact mwe_Y_bdd m s hs _ hω c l hl)
  have hI : ∀ l ∈ Finset.range m, Integrable ((mwe_allS L c (m + 1)).indicator
      (fun ω : ℕ → ℝ × Bool => mwe_Y m s (fun t => (ω t).1) c l)) Q :=
    fun l hl => (hYi l (Finset.mem_range.1 hl)).indicator (mwe_allS_meas L hL c (m + 1))
  have hai : Integrable (fun ω : ℕ → ℝ × Bool => max 0 (s - (ω c).1)) Q :=
    mwe_int_bdd κ _ (mwe_a_meas s c) s (by
      filter_upwards [hnn] with ω hω
      exact ⟨le_max_left _ _, max_le hs (by linarith [hω c])⟩)
  calc (m : ℝ) * ∫ ω, (mwe_allS L c (m + 1)).indicator
        (fun ω => mwe_Y m s (fun t => (ω t).1) c (m - 1)) ω ∂Q
      = ∑ l ∈ Finset.range m, ∫ ω, (mwe_allS L c (m + 1)).indicator
          (fun ω => mwe_Y m s (fun t => (ω t).1) c l) ω ∂Q := by
        rw [Finset.sum_congr rfl (fun l hl => mwe_E_Y_eq κ L hL m hm s c l
          (Finset.mem_range.1 hl)), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∫ ω, ∑ l ∈ Finset.range m, (mwe_allS L c (m + 1)).indicator
          (fun ω => mwe_Y m s (fun t => (ω t).1) c l) ω ∂Q :=
        (integral_finsetSum _ hI).symm
    _ ≤ ∫ ω, (mwe_allS L c (m + 1)).indicator (fun ω => max 0 (s - (ω c).1)) ω ∂Q := by
        refine integral_mono_ae (integrable_finsetSum _ hI)
          (hai.indicator (mwe_allS_meas L hL c (m + 1))) ?_
        filter_upwards [hnn] with ω hω
        by_cases h : ω ∈ mwe_allS L c (m + 1)
        · simp only [Set.indicator_of_mem h]
          exact mwe_sumY_le m s _ hω c
        · simp only [Set.indicator_of_notMem h, Finset.sum_const_zero, le_refl]
    _ = (∫ y, max 0 (s - y) ∂μ) * ρ ^ m := mwe_E_a κ μ hκ L hL ρ hρ0 hκL s hLs m c

/-- The expected charge of a start. -/
lemma mwe_E_T (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (μ : Measure ℝ)
    (hκ : κ.map Prod.fst = μ) (hμ : μ (Set.Iio 0) = 0) (L : Set (ℝ × Bool))
    (hL : MeasurableSet L) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hκL : κ L = ENNReal.ofReal ρ)
    (s : ℝ) (hs : 0 ≤ s) (hLs : ∀ x : ℝ × Bool, x.1 < s → x ∈ L) (m : ℕ) (hm : 1 ≤ m)
    (c : ℕ) :
    ∫ ω, mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c
        ∂(Measure.infinitePi (fun _ : ℕ => κ))
      ≤ (1 - ρ) / (1 - ρ ^ m) * ∫ ω, mwe_H m s (fun t => (ω t).1) c
          ∂(Measure.infinitePi (fun _ : ℕ => κ))
        + (1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1) / m * ∫ y, max 0 (s - y) ∂μ := by
  set Q := Measure.infinitePi (fun _ : ℕ => κ)
  set lam := (1 - ρ) / (1 - ρ ^ m) with hlam
  set B := ∫ y, max 0 (s - y) ∂μ with hB
  have hnn := mwe_ae_nonneg κ μ hκ hμ
  have hρm : ρ ^ m < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hB0 : 0 ≤ B := integral_nonneg (fun y => le_max_left _ _)
  have hHi : Integrable (fun ω : ℕ → ℝ × Bool => mwe_H m s (fun t => (ω t).1) c) Q :=
    mwe_int_bdd κ _ (mwe_H_meas m s c) s (by
      filter_upwards [hnn] with ω hω
      exact mwe_H_bdd m s hs _ hω c)
  have hXi : Integrable (fun ω : ℕ → ℝ × Bool => mwe_X m s (fun t => (ω t).1) c) Q :=
    mwe_int_bdd κ _ (mwe_X_meas m s c) s (by
      filter_upwards [hnn] with ω hω
      exact mwe_X_bdd m s hs _ hω c)
  have hYi : Integrable (fun ω : ℕ → ℝ × Bool => mwe_Y m s (fun t => (ω t).1) c (m - 1)) Q :=
    mwe_int_bdd κ _ (mwe_Y_meas m s c (m - 1)) s (by
      filter_upwards [hnn] with ω hω
      exact mwe_Y_bdd m s hs _ hω c (m - 1) (by omega))
  have hselI := (hHi.indicator (mwe_allS_meas L hL c m)).indicator
    (mwe_runS_meas L hL m (c + m) 0)
  have hunsI := (hXi.indicator (mwe_allS_meas L hL c (m + 1))).indicator
    (mwe_runS_meas L hL m (c + m + 1) (m - 1)).compl
  -- the selected part
  have h1 : ∫ ω, (mwe_allS L c m).indicator (fun ω => mwe_H m s (fun t => (ω t).1) c) ω ∂Q
      ≤ ∫ ω, mwe_H m s (fun t => (ω t).1) c ∂Q := by
    refine integral_mono_ae (hHi.indicator (mwe_allS_meas L hL c m)) hHi
      (Eventually.of_forall (fun ω => ?_))
    by_cases h : ω ∈ mwe_allS L c m
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; exact mwe_H_nonneg _ _ _ _
  -- the unselected part
  have h2 : ∫ ω, (mwe_allS L c (m + 1)).indicator (fun ω => mwe_X m s (fun t => (ω t).1) c) ω ∂Q
      ≤ ∫ ω, (mwe_allS L c (m + 1)).indicator
          (fun ω => mwe_Y m s (fun t => (ω t).1) c (m - 1)) ω ∂Q := by
    refine integral_mono_ae (hXi.indicator (mwe_allS_meas L hL c (m + 1)))
      (hYi.indicator (mwe_allS_meas L hL c (m + 1))) ?_
    filter_upwards [hnn] with ω hω
    by_cases h : ω ∈ mwe_allS L c (m + 1)
    · simp only [Set.indicator_of_mem h]
      exact mwe_X_le_Y m hm s _ hω c
    · simp only [Set.indicator_of_notMem h, le_refl]
  have h3 := mwe_E_Y κ μ hκ hμ L hL ρ hρ0 hκL s hs hLs m hm c
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h4 : ∫ ω, (mwe_allS L c (m + 1)).indicator (fun ω => mwe_X m s (fun t => (ω t).1) c) ω ∂Q
      ≤ B * ρ ^ m / m := by
    rw [le_div_iff₀ hm0]
    nlinarith
  have hfac0 : 0 ≤ 1 - ρ ^ (m - 1) * lam := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have hden : 0 < 1 - ρ ^ (k + 1) := by linarith
    rw [hlam, sub_nonneg, ← mul_div_assoc, div_le_one hden]
    rw [pow_succ]
    nlinarith
  have hsplit : (fun ω => mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c) = fun ω =>
      (mwe_runS L m (c + m) 0).indicator ((mwe_allS L c m).indicator
          (fun ω => mwe_H m s (fun t => (ω t).1) c)) ω +
      (mwe_runS L m (c + m + 1) (m - 1))ᶜ.indicator ((mwe_allS L c (m + 1)).indicator
          (fun ω => mwe_X m s (fun t => (ω t).1) c)) ω :=
    funext (fun ω => mwe_T_split L m s c ω)
  rw [hsplit, integral_add hselI hunsI, mwe_E_sel κ L hL ρ hρ0 hρ1 hκL m hm s c,
    mwe_E_uns κ L hL ρ hρ0 hρ1 hκL m hm s c]
  have e : B * ρ ^ m / m * (1 - ρ ^ (m - 1) * lam) = (1 - lam) * ρ ^ (m - 1) / m * B := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hden : (1 : ℝ) - ρ ^ (k + 1) ≠ 0 := by linarith
    rw [hlam]
    field_simp
    ring
  calc (∫ ω, (mwe_allS L c m).indicator (fun ω => mwe_H m s (fun t => (ω t).1) c) ω ∂Q) * lam
        + (∫ ω, (mwe_allS L c (m + 1)).indicator
            (fun ω => mwe_X m s (fun t => (ω t).1) c) ω ∂Q) * (1 - ρ ^ (m - 1) * lam)
      ≤ (∫ ω, mwe_H m s (fun t => (ω t).1) c ∂Q) * lam
        + B * ρ ^ m / m * (1 - ρ ^ (m - 1) * lam) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hlam0) (mul_le_mul_of_nonneg_right h4 hfac0)
    _ = lam * ∫ ω, mwe_H m s (fun t => (ω t).1) c ∂Q + (1 - lam) * ρ ^ (m - 1) / m * B := by
        rw [e]; ring

/-- In the product space, `E P_n(s) ≤ n (λ E(s - Z)⁺ + (1 - λ) ρ^{m-1} E(s - D)⁺ / m)`. -/
lemma mwe_E_pack (κ : Measure (ℝ × Bool)) [IsProbabilityMeasure κ] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hκ : κ.map Prod.fst = μ) (hμ : μ (Set.Iio 0) = 0)
    (L : Set (ℝ × Bool)) (hL : MeasurableSet L) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hκL : κ L = ENNReal.ofReal ρ) (s : ℝ) (hs : 0 ≤ s)
    (hLs : ∀ x : ℝ × Bool, x.1 < s → x ∈ L) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    ∫ ω, packing m n (fun k => (ω k).1) (fun _ => s) ∂(Measure.infinitePi (fun _ : ℕ => κ))
      ≤ n * ((1 - ρ) / (1 - ρ ^ m) *
          ∫ x, max 0 (s - ∑ j : Fin m, x j) ∂(Measure.pi (fun _ : Fin m => μ))
        + (1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1) / m * ∫ y, max 0 (s - y) ∂μ) := by
  set Q := Measure.infinitePi (fun _ : ℕ => κ)
  set R := (1 - ρ) / (1 - ρ ^ m) *
          ∫ x, max 0 (s - ∑ j : Fin m, x j) ∂(Measure.pi (fun _ : Fin m => μ))
        + (1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1) / m * ∫ y, max 0 (s - y) ∂μ with hR
  have hnn := mwe_ae_nonneg κ μ hκ hμ
  have hfin := mwe_ae_fin κ L hL ρ hρ0 hρ1 hκL
  have hTi : ∀ c, Integrable (fun ω : ℕ → ℝ × Bool =>
      mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c) Q := by
    intro c
    have hsplit : (fun ω => mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c) = fun ω =>
        (mwe_runS L m (c + m) 0).indicator ((mwe_allS L c m).indicator
            (fun ω => mwe_H m s (fun t => (ω t).1) c)) ω +
        (mwe_runS L m (c + m + 1) (m - 1))ᶜ.indicator ((mwe_allS L c (m + 1)).indicator
            (fun ω => mwe_X m s (fun t => (ω t).1) c)) ω :=
      funext (fun ω => mwe_T_split L m s c ω)
    rw [hsplit]
    have hHi : Integrable (fun ω : ℕ → ℝ × Bool => mwe_H m s (fun t => (ω t).1) c) Q :=
      mwe_int_bdd κ _ (mwe_H_meas m s c) s (by
        filter_upwards [hnn] with ω hω
        exact mwe_H_bdd m s hs _ hω c)
    have hXi : Integrable (fun ω : ℕ → ℝ × Bool => mwe_X m s (fun t => (ω t).1) c) Q :=
      mwe_int_bdd κ _ (mwe_X_meas m s c) s (by
        filter_upwards [hnn] with ω hω
        exact mwe_X_bdd m s hs _ hω c)
    exact ((hHi.indicator (mwe_allS_meas L hL c m)).indicator
      (mwe_runS_meas L hL m (c + m) 0)).add ((hXi.indicator
        (mwe_allS_meas L hL c (m + 1))).indicator
        (mwe_runS_meas L hL m (c + m + 1) (m - 1)).compl)
  have hA : ∀ c, ∫ ω, mwe_H m s (fun t => (ω t).1) c ∂Q
      = ∫ x, max 0 (s - ∑ j : Fin m, x j) ∂(Measure.pi (fun _ : Fin m => μ)) := by
    intro c
    exact mwe_E_H Q μ (fun t ω => (ω t).1) (fun t => mwe_d_meas t) c m
      (mwe_law_Q κ μ hκ c m) s
  have hTc : ∀ c, ∫ ω, mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c ∂Q ≤ R := by
    intro c
    have := mwe_E_T κ μ hκ hμ L hL ρ hρ0 hρ1 hκL s hs hLs m hm c
    rw [hA c] at this
    exact this
  calc ∫ ω, packing m n (fun k => (ω k).1) (fun _ => s) ∂Q
      ≤ ∫ ω, ∑ c ∈ Finset.range n, mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c ∂Q := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun ω => ?_))
          (integrable_finsetSum _ (fun c _ => hTi c)) ?_
        · exact mwe_packing_nonneg m hm _ _ n
        · filter_upwards [hnn, hfin] with ω hω1 hω2
          exact mwe_packing_le (fun t => ω t ∈ L) m hm s (fun t => (ω t).1) hω1
            (fun t ht => hLs _ ht) hω2 n
    _ = ∑ c ∈ Finset.range n, ∫ ω, mwe_T (fun t => ω t ∈ L) m s (fun t => (ω t).1) c ∂Q :=
        integral_finsetSum _ (fun c _ => hTi c)
    _ ≤ ∑ c ∈ Finset.range n, R := Finset.sum_le_sum (fun c _ => hTc c)
    _ = n * R := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## The coin that splits the atom at `z*` -/

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma mwe_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iio (nvTarget μ h p))).toReal ≤ p / (p + h) := by
  have hlow : ∀ y, y < nvTarget μ h p → μ (Set.Iic y) ≤ ENNReal.ofReal (p / (p + h)) := by
    intro y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (Set.Iic_subset_Iio.2 hy0)
        _ = 0 := hμ
        _ ≤ _ := zero_le
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic y))]
      apply ENNReal.ofReal_le_ofReal
      by_contra hcon
      have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal} :=
        ⟨hy0, (not_le.1 hcon).le⟩
      have hzy : nvTarget μ h p ≤ y := csInf_le ⟨0, fun a ha => ha.1⟩ hmem
      linarith
  have hIio : μ (Set.Iio (nvTarget μ h p)) ≤ ENNReal.ofReal (p / (p + h)) := by
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hU : Set.Iio (nvTarget μ h p)
        = ⋃ n : ℕ, Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        linarith [hpos n]
    have hmono : Monotone (fun n : ℕ => Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.2
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hab'
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hlow _ (by linarith [hpos n])
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hp.le (by linarith)) hIio

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
theorem mwe_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
    (hp : 0 < p) : p / (p + h) ≤ (μ (Set.Iic (nvTarget μ h p))).toReal := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hne : {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}.Nonempty := by
    obtain ⟨y, hy1, hy2⟩ :=
      (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hρ1)).and (eventually_ge_atTop 0)).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  unfold nvTarget
  set z := sInf {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}
  have hrc : Tendsto (cdf μ) (𝓝[>] z) (𝓝 (cdf μ z)) :=
    ((cdf μ).right_continuous z).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] z, p / (p + h) ≤ cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    rw [← hcdf]
    exact ha.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Iic_subset_Iic.2 hay.le)))
  rw [hcdf]
  exact ge_of_tendsto hrc hev

/-- A coin probability `θ` with `μ(D < z) + θ μ{z} = ρ`. -/
lemma mwe_theta (μ : Measure ℝ) [IsProbabilityMeasure μ] (z ρ : ℝ)
    (h1 : (μ (Set.Iio z)).toReal ≤ ρ) (h2 : ρ ≤ (μ (Set.Iic z)).toReal) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ (Set.Iio z) + μ {z} * ENNReal.ofReal θ = ENNReal.ofReal ρ := by
  have hsplit : μ (Set.Iic z) = μ (Set.Iio z) + μ {z} := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_left.2 (fun x hx hx' => by
      rw [Set.mem_Iio] at hx; rw [Set.mem_singleton_iff] at hx'; linarith))
      (measurableSet_singleton z)]
  set a := (μ (Set.Iio z)).toReal with ha
  set b := (μ {z}).toReal with hb
  have hab : (μ (Set.Iic z)).toReal = a + b := by
    rw [hsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hIio : μ (Set.Iio z) = ENNReal.ofReal a := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hz : μ {z} = ENNReal.ofReal b := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rcases eq_or_lt_of_le hb0 with hb' | hb'
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rw [ENNReal.ofReal_zero, mul_zero, add_zero, hIio]
    congr 1
    linarith
  · refine ⟨(ρ - a) / b, div_nonneg (by linarith) hb'.le, (div_le_one hb').2 (by linarith), ?_⟩
    rw [hIio, hz, ← ENNReal.ofReal_mul hb0, show b * ((ρ - a) / b) = ρ - a by field_simp,
      ← ENNReal.ofReal_add ha0 (by linarith)]
    congr 1
    ring

/-- A coin with success probability `θ`. -/
noncomputable def mwe_coin (θ : ℝ) : Measure Bool :=
  ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false

lemma mwe_coin_prob (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : IsProbabilityMeasure (mwe_coin θ) := by
  constructor
  simp only [mwe_coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma mwe_coin_true (θ : ℝ) : mwe_coin θ {true} = ENNReal.ofReal θ := by
  simp [mwe_coin]

/-- Low pairs: demand below `z`, or at `z` with a successful coin. -/
def mwe_Lz (z : ℝ) : Set (ℝ × Bool) := {x | x.1 < z ∨ (x.1 = z ∧ x.2 = true)}

lemma mwe_Lz_eq (z : ℝ) : mwe_Lz z = (Set.Iio z) ×ˢ Set.univ ∪ ({z} ×ˢ {true}) := by
  ext ⟨a, b⟩
  simp only [mwe_Lz, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
    and_true, Set.mem_singleton_iff]

lemma mwe_Lz_meas (z : ℝ) : MeasurableSet (mwe_Lz z) := by
  rw [mwe_Lz_eq]
  exact (measurableSet_Iio.prod MeasurableSet.univ).union
    ((measurableSet_singleton z).prod (measurableSet_singleton true))

lemma mwe_Lz_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : Measure Bool)
    [IsProbabilityMeasure ν] (z : ℝ) :
    (μ.prod ν) (mwe_Lz z) = μ (Set.Iio z) + μ {z} * ν {true} := by
  have hdisj : Disjoint ((Set.Iio z) ×ˢ (Set.univ : Set Bool)) ({z} ×ˢ {true}) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, -⟩ ⟨hx2, -⟩
    rw [Set.mem_Iio] at hx1
    rw [Set.mem_singleton_iff] at hx2
    linarith
  rw [mwe_Lz_eq, measure_union hdisj ((measurableSet_singleton z).prod
    (measurableSet_singleton true)), Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s)
    (hsz : s ≤ nvTarget μ h p) (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
      atTop (nhds W)) :
    W ≤ (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) *
          ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P +
        (1 - (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m)) * (p / (p + h)) ^ (m - 1) / m *
          ∫ y, max 0 (s - y) ∂μ := by
  have hρ0 : 0 ≤ p / (p + h) := div_nonneg hp.le (by linarith)
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := mwe_theta μ (nvTarget μ h p) (p / (p + h))
    (mwe_Iio_le μ hμ h p hh hp) (mwe_cdf_ge μ h p hh hp)
  have := mwe_coin_prob θ hθ0 hθ1
  have hκ : (μ.prod (mwe_coin θ)).map Prod.fst = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hκL : (μ.prod (mwe_coin θ)) (mwe_Lz (nvTarget μ h p)) = ENNReal.ofReal (p / (p + h)) := by
    rw [mwe_Lz_prob, mwe_coin_true, hθ]
  have hLs : ∀ x : ℝ × Bool, x.1 < s → x ∈ mwe_Lz (nvTarget μ h p) :=
    fun x hx => Or.inl (lt_of_lt_of_le hx hsz)
  have hAS : ∫ ω, max 0 (s - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P
      = ∫ x, max 0 (s - ∑ j : Fin m, x j) ∂(Measure.pi (fun _ : Fin m => μ)) := by
    have := mwe_E_H S.P μ S.D (mwe_D_meas S) 0 m (mwe_law_S S 0 m) s
    simpa only [zero_add] using this
  have hbound : ∀ n : ℕ, ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P
      ≤ n * ((1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) *
          ∫ x, max 0 (s - ∑ j : Fin m, x j) ∂(Measure.pi (fun _ : Fin m => μ))
        + (1 - (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m)) * (p / (p + h)) ^ (m - 1) / m *
          ∫ y, max 0 (s - y) ∂μ) := by
    intro n
    have hlawS : S.P.map (fun ω (i : Fin n) => S.D i ω) = Measure.pi (fun _ : Fin n => μ) := by
      have := mwe_law_S S 0 n
      simpa only [zero_add] using this
    have hlawQ : (Measure.infinitePi (fun _ : ℕ => μ.prod (mwe_coin θ))).map
        (fun ω (i : Fin n) => (ω i).1) = Measure.pi (fun _ : Fin n => μ) := by
      have := mwe_law_Q (μ.prod (mwe_coin θ)) μ hκ 0 n
      simpa only [zero_add] using this
    rw [mwe_E_pi S.P μ S.D (mwe_D_meas S) n hlawS m hm s,
      ← mwe_E_pi _ μ (fun (t : ℕ) (ω : ℕ → ℝ × Bool) => (ω t).1) (fun t => mwe_d_meas t) n
        hlawQ m hm s]
    exact mwe_E_pack (μ.prod (mwe_coin θ)) μ hκ hμ (mwe_Lz (nvTarget μ h p))
      (mwe_Lz_meas _) (p / (p + h)) hρ0 hρ1 hκL s hs hLs m hm n
  rw [hAS]
  refine le_of_tendsto hW (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn0]
  have := hbound n
  linarith
