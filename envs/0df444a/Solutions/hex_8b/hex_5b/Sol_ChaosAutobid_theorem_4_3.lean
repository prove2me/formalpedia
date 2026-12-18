-- Prove2me | solution 1 for ChaosAutobid.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:42:40.302457+00:00
-- url     : https://prove2.me/submissions/68256daf-5016-4893-bbe7-0f04df1b5a93

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete
import Definitions.hex_de.hex_93.Def_ChaosAutobid_LiYorke
import Theorems.hex_50.hex_ed.Thm_Devaney_period_three_implies_all_periods
namespace ChaosAutobid.Diag
open ChaosAutobid
section General
variable {n k : ℕ} (I : Instance n k) (m : Fin n → ℝ) (j : Fin k)
lemma topBid_eq_of (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hmax : ∀ i, I.bid m i j ≤ I.bid m w j) : I.topBid m j = I.bid m w j := by
  unfold Instance.topBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hres, Option.toFinset_none, Finset.union_empty, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hpos
    · exact hmax i
  · apply Finset.le_max'
    simp [hres]
lemma numTop_eq_one (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) : I.numTop m j = 1 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  unfold Instance.numTop
  rw [hres, htop]
  have : (Finset.univ.filter (fun i => I.bid m i j = I.bid m w j)) = {w} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact (hstrict i hne).ne h
    · rintro rfl; rfl
  rw [this]
  simp
lemma item_util_winner (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) :
    I.val w j * I.alloc m w j - I.payment m w j = I.val w j - I.compBid m w j := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have hnum := numTop_eq_one I m j w hres hpos hstrict
  have ha : I.alloc m w j = 1 := by
    unfold Instance.alloc
    rw [htop, hnum]; simp
  unfold Instance.payment
  rw [ha]; ring
lemma item_util_loser (w i : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) (hi : i ≠ w) :
    I.val i j * I.alloc m i j - I.payment m i j = 0 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have ha : I.alloc m i j = 0 := by
    unfold Instance.alloc
    rw [htop, if_neg (hstrict i hi).ne]
  unfold Instance.payment
  rw [ha]; ring
lemma compBid_two (I : Instance 2 k) (m : Fin 2 → ℝ) (j : Fin k) (w : Fin 2)
    (hres : I.reserve j = none) (hnn : 0 ≤ I.bid m (1 - w) j) :
    I.compBid m w j = I.bid m (1 - w) j := by
  unfold Instance.compBid
  have hE : (Finset.univ.erase w) = {1 - w} := by
    ext i; fin_cases w <;> fin_cases i <;> simp
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hE, hres, Option.toFinset_none, Finset.union_empty, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hnn
    · exact le_rfl
  · apply Finset.le_max'; simp [hE, hres]
end General
lemma instance9_utility_diag (v : ℝ) (hv : 1 < v) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instance9 v hv).toSystem.utility (fun _ => m) i = v - m := by
  set I := instance9 v hv with hI
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instance9]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instance9]
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp
lemma instanceRicker_utility_diag (k : ℝ) (hk : 1 < k) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instanceRicker k hk).toSystem.utility (fun _ => m) i = 1 - m / k := by
  set I := instanceRicker k hk with hI
  have hk0 : 0 < k := by linarith
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instanceRicker]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instanceRicker]
  have hlt : 1 / k < 1 := by rw [div_lt_one hk0]; exact hk
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m / k := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp <;> ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp
lemma map9_eq (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    map9 v hv η m = m * Real.exp (η * (v - m)) := by
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm]
lemma rickerDiag_eq (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    rickerDiag k hk η m = m * Real.exp (η * (1 - m / k)) := by
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm]
lemma entropicStep9_diag (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    (instance9 v hv).toSystem.entropicStep η (fun _ => m) = fun _ => map9 v hv η m := by
  funext i
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm, instance9_utility_diag v hv m hm]
lemma entropicStepRicker_diag (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) = fun _ => rickerDiag k hk η m := by
  funext i
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm, instanceRicker_utility_diag k hk m hm]
open ChaosAutobid Filter Topology
noncomputable def f9 (v η : ℝ) (t : ℝ) : ℝ := t * Real.exp (η * (v - t))
lemma f9_pos (v η t : ℝ) (ht : 0 < t) : 0 < f9 v η t := by unfold f9; positivity
lemma map9_eq_f9 (v : ℝ) (hv : 1 < v) (η t : ℝ) (ht : 0 < t) : map9 v hv η t = f9 v η t :=
  map9_eq v hv η t ht
lemma map9_iter_eq (v : ℝ) (hv : 1 < v) (η t : ℝ) (ht : 0 < t) (n : ℕ) :
    (map9 v hv η)^[n] t = (f9 v η)^[n] t ∧ 0 < (f9 v η)^[n] t := by
  induction n with
  | zero => exact ⟨rfl, ht⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨map9_eq_f9 v hv η _ ih.2, f9_pos v η _ ih.2⟩
lemma hasDerivAt_f9 (v η t : ℝ) :
    HasDerivAt (f9 v η) (Real.exp (η * (v - t)) * (1 - η * t)) t := by
  have h1 : HasDerivAt (fun t => η * (v - t)) (-η) t := by
    have := ((hasDerivAt_id t).const_sub v).const_mul η
    simpa using this
  have h2 := (h1.exp)
  have h3 : HasDerivAt (f9 v η) (1 * Real.exp (η * (v - t)) + t * (Real.exp (η * (v - t)) * -η)) t :=
    (hasDerivAt_id t).mul h2
  convert h3 using 1; ring
lemma f9_three (v η t : ℝ) :
    (f9 v η)^[3] t = t * Real.exp (η * (3 * v - t - f9 v η t - f9 v η (f9 v η t))) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold f9
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring
lemma f9_gt_v (v η t : ℝ) (hη : 1 ≤ η) (ht1 : 1 < t) (htv : t < v) : v < f9 v η t := by
  unfold f9
  have hd : 0 < v - t := by linarith
  have h1 : 1 + η * (v - t) ≤ Real.exp (η * (v - t)) := by
    have := Real.add_one_le_exp (η * (v - t)); linarith
  have h2 : v - t ≤ η * (v - t) := by nlinarith
  have ht0 : 0 < t := by linarith
  have h3 : v < t * (1 + (v - t)) := by nlinarith
  nlinarith
theorem period3_point (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∃ m ∈ Set.Ioo 1 v, (map9 v hv η)^[3] m = m ∧ map9 v hv η m ≠ m ∧
      (map9 v hv η)^[2] m ≠ map9 v hv η m := by
  have hη1 : 1 ≤ η := le_trans (le_max_left _ _) hη
  have hηl : Real.log (3 * v - 1) / (v - 1) ≤ η := le_trans (le_max_right _ _) hη
  have hv1 : 0 < v - 1 := by linarith
  set f := f9 v η with hfdef
  set g : ℝ → ℝ := fun t => 3 * v - t - f t - f (f t) with hg
  have hfc : Continuous f := by
    rw [hfdef]; unfold f9; fun_prop
  have hgc : Continuous g := by
    rw [hg]; fun_prop
  have hf1 : 3 * v - 1 ≤ f 1 := by
    rw [hfdef]; unfold f9
    rw [one_mul]
    have : Real.log (3 * v - 1) ≤ η * (v - 1) := by
      rw [div_le_iff₀ hv1] at hηl; linarith
    calc 3 * v - 1 = Real.exp (Real.log (3 * v - 1)) := by
          rw [Real.exp_log]; linarith
      _ ≤ _ := Real.exp_le_exp.2 this
  have hg1 : g 1 < 0 := by
    have : 0 < f (f 1) := f9_pos v η _ (f9_pos v η 1 one_pos)
    simp only [hg]; linarith
  have hfv : f v = v := by rw [hfdef]; unfold f9; simp
  have hgv : g v = 0 := by simp only [hg]; rw [hfv, hfv]; ring
  set a := 1 - η * v with ha
  have hfd : ∀ t, HasDerivAt f (Real.exp (η * (v - t)) * (1 - η * t)) t := hasDerivAt_f9 v η
  have hfdv : HasDerivAt f a v := by
    have := hfd v; simpa [ha] using this
  have hffd : HasDerivAt (f ∘ f) (a * a) v := by
    have h := (hfd (f v)).comp v hfdv
    rw [hfv] at h
    exact h.congr_deriv (by rw [sub_self, mul_zero, Real.exp_zero, one_mul])
  have hgd : HasDerivAt g (-1 - a - a * a) v := by
    have := (((hasDerivAt_const v (3 * v)).sub (hasDerivAt_id' v)).sub hfdv).sub hffd
    exact this.congr_deriv (by ring)
  have hneg : -1 - a - a * a < 0 := by nlinarith [sq_nonneg (a + 1/2)]
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hgd).eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
  obtain ⟨ε, hε, hball⟩ := hsl
  set t0 := v - min (ε / 2) ((v - 1) / 2) with ht0
  have hmin_pos : 0 < min (ε / 2) ((v - 1) / 2) := lt_min (by linarith) (by linarith)
  have ht0v : t0 < v := by rw [ht0]; linarith
  have ht01 : 1 < t0 := by
    rw [ht0]; have := min_le_right (ε / 2) ((v - 1) / 2); linarith
  have hgt0 : 0 < g t0 := by
    have hdist : dist t0 v < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have := min_le_left (ε / 2) ((v - 1) / 2); rw [ht0]; linarith
    have hs := hball hdist (by simp; linarith)
    rw [slope_def_field] at hs
    rw [hgv] at hs
    have hden : t0 - v < 0 := by linarith
    have := (div_neg_iff.1 hs)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  obtain ⟨m, hm, hgm⟩ : ∃ m ∈ Set.Icc 1 t0, g m = 0 :=
    intermediate_value_Icc ht01.le hgc.continuousOn ⟨hg1.le, hgt0.le⟩
  have hm1 : 1 < m := by
    rcases eq_or_lt_of_le hm.1 with h | h
    · rw [← h] at hgm; linarith
    · exact h
  have hmv : m < v := lt_of_le_of_lt hm.2 ht0v
  have hm0 : 0 < m := by linarith
  refine ⟨m, ⟨hm1, hmv⟩, ?_, ?_, ?_⟩
  · rw [(map9_iter_eq v hv η m hm0 3).1, f9_three]
    have : 3 * v - m - f9 v η m - f9 v η (f9 v η m) = 0 := hgm
    rw [this]; simp
  · rw [map9_eq_f9 v hv η m hm0]
    have := f9_gt_v v η m hη1 hm1 hmv; linarith
  · rw [(map9_iter_eq v hv η m hm0 2).1, map9_eq_f9 v hv η m hm0]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have hfm := f9_gt_v v η m hη1 hm1 hmv
    intro h
    have hpos := f9_pos v η m hm0
    rw [show f9 v η (f9 v η m) = f9 v η m * Real.exp (η * (v - f9 v η m)) from rfl] at h
    have h' : Real.exp (η * (v - f9 v η m)) = 1 := by
      have h2 : f9 v η m * Real.exp (η * (v - f9 v η m)) = f9 v η m * 1 := by rw [mul_one]; exact h
      exact mul_left_cancel₀ hpos.ne' h2
    rw [Real.exp_eq_one_iff] at h'
    have : η * (v - f9 v η m) < 0 := by
      have : v - f9 v η m < 0 := by linarith
      nlinarith
    linarith
theorem period3_minimalPeriod (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∃ m ∈ Set.Ioo 1 v, Function.minimalPeriod (map9 v hv η) m = 3 := by
  obtain ⟨m, hm, h3, h1, -⟩ := period3_point v hv η hη
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨m, hm, Function.minimalPeriod_eq_prime h3 h1⟩
end ChaosAutobid.Diag
open Set Filter
namespace ChaosAutobid.LiYorke
theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
  have := congrFun hn n
  simp at this
theorem iterate_continuousOn (G : ℝ → ℝ) (D s : Set ℝ) (hG : ContinuousOn G D) :
    ∀ k : ℕ, (∀ i < k, MapsTo (G^[i]) s D) → ContinuousOn (G^[k]) s := by
  intro k
  induction k with
  | zero => intro _; simpa using continuousOn_id
  | succ k ih =>
    intro hm
    have h1 : ContinuousOn (G^[k]) s := ih (fun i hi => hm i (by omega))
    have : ContinuousOn (G ∘ G^[k]) s := hG.comp h1 (hm k (by omega))
    rw [Function.iterate_succ']; exact this
theorem chain_exists (G : ℝ → ℝ) (D : Set ℝ) (hG : ContinuousOn G D)
    (C : ℕ → Set ℝ) (hc : ∀ i, IsCompact (C i)) (hD : ∀ i, C i ⊆ D)
    (hne0 : ∀ i, (C i).Nonempty) (hcov : ∀ i, C (i+1) ⊆ G '' C i) :
    ∃ x, ∀ i, G^[i] x ∈ C i := by
  set K : ℕ → Set ℝ := fun n => {x | ∀ i ≤ n, G^[i] x ∈ C i} with hK
  have hcont : ∀ n, ContinuousOn (G^[n]) (K n) := by
    intro n
    apply iterate_continuousOn G D (K n) hG n
    intro i hi x hx
    exact hD i (hx i hi.le)
  have hcont' : ∀ n, ContinuousOn (G^[n+1]) (K n) := by
    intro n
    have : ContinuousOn (G ∘ G^[n]) (K n) := hG.comp (hcont n) (fun x hx => hD n (hx n le_rfl))
    rw [Function.iterate_succ']; exact this
  have hclosed : ∀ n, IsClosed (K n) := by
    intro n
    induction n with
    | zero =>
      have : K 0 = C 0 := by
        ext x; simp [hK]
      rw [this]; exact (hc 0).isClosed
    | succ n ih =>
      have : K (n+1) = K n ∩ (G^[n+1]) ⁻¹' C (n+1) := by
        ext x
        simp only [hK, mem_ofPred_eq, mem_inter_iff, mem_preimage]
        constructor
        · intro h; exact ⟨fun i hi => h i (by omega), h (n+1) le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_ge i (n+1) with h | h
          · exact h1 i (by omega)
          · have : i = n+1 := by omega
            subst this; exact h2
      rw [this]
      exact (hcont' n).preimage_isClosed_of_isClosed ih (hc (n+1)).isClosed
  have hback : ∀ n, ∀ y ∈ C n, ∃ x, G^[n] x = y ∧ ∀ i ≤ n, G^[i] x ∈ C i := by
    intro n
    induction n with
    | zero => intro y hy; exact ⟨y, rfl, fun i hi => by
        have : i = 0 := by omega
        subst this; simpa using hy⟩
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hcov n hy
      obtain ⟨x, hx, hxi⟩ := ih z hz
      refine ⟨x, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hx]
      · intro i hi
        rcases Nat.lt_or_ge i (n+1) with h | h
        · exact hxi i (by omega)
        · have : i = n+1 := by omega
          subst this
          rw [Function.iterate_succ_apply', hx]; exact hy
  have hne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨y, hy⟩ := hne0 n
    obtain ⟨x, -, hx⟩ := hback n y hy
    exact ⟨x, hx⟩
  have hK0 : IsCompact (K 0) :=
    (hc 0).of_isClosed_subset (hclosed 0) (fun x hx => by simpa using hx 0 le_rfl)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n x hx i hi => hx i (by omega)) hne hK0 hclosed
  rw [mem_iInter] at hx
  exact ⟨x, fun i => hx i i le_rfl⟩
end ChaosAutobid.LiYorke
open Set Filter
namespace ChaosAutobid.LiYorke
theorem exact_image_aux (φ : ℝ → ℝ) {p q lo hi : ℝ} (hpq : p ≤ q)
    (hφ : ContinuousOn φ (Icc p q)) (hp : φ p = lo) (hq : φ q = hi) (hlh : lo ≤ hi) :
    ∃ x y, p ≤ x ∧ x ≤ y ∧ y ≤ q ∧ φ '' Icc x y = Icc lo hi := by
  set P := Icc p q ∩ φ ⁻¹' {lo} with hP
  have hPc : IsClosed P := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hpP : p ∈ P := ⟨⟨le_rfl, hpq⟩, hp⟩
  have hPb : BddAbove P := ⟨q, fun t ht => ht.1.2⟩
  set x := sSup P with hx
  have hxP : x ∈ P := hPc.csSup_mem ⟨p, hpP⟩ hPb
  have hpx : p ≤ x := le_csSup hPb hpP
  have hxq : x ≤ q := hxP.1.2
  set Q := Icc x q ∩ φ ⁻¹' {hi} with hQ
  have hQc : IsClosed Q :=
    (hφ.mono (Icc_subset_Icc hpx le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hqQ : q ∈ Q := ⟨⟨hxq, le_rfl⟩, hq⟩
  have hQb : BddBelow Q := ⟨x, fun t ht => ht.1.1⟩
  set y := sInf Q with hy
  have hyQ : y ∈ Q := hQc.csInf_mem ⟨q, hqQ⟩ hQb
  have hxy : x ≤ y := hyQ.1.1
  have hyq : y ≤ q := hyQ.1.2
  have hφx : φ x = lo := hxP.2
  have hφy : φ y = hi := hyQ.2
  refine ⟨x, y, hpx, hxy, hyq, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    constructor
    · by_contra h
      push Not at h
      have hc : ContinuousOn φ (Icc t y) := hφ.mono (Icc_subset_Icc (hpx.trans ht.1) hyq)
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.2 hc ⟨h.le, hφy ▸ hlh⟩
      have hsP : s ∈ P := ⟨⟨hpx.trans (ht.1.trans hs.1), hs.2.trans hyq⟩, hs'⟩
      have : s ≤ x := le_csSup hPb hsP
      have hst : t = x := le_antisymm (hs.1.trans this) ht.1
      rw [hst, hφx] at h
      exact lt_irrefl _ h
    · by_contra h
      push Not at h
      have hc : ContinuousOn φ (Icc x t) := hφ.mono (Icc_subset_Icc hpx (ht.2.trans hyq))
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1 hc ⟨hφx ▸ hlh, h.le⟩
      have hsQ : s ∈ Q := ⟨⟨hs.1, hs.2.trans (ht.2.trans hyq)⟩, hs'⟩
      have : y ≤ s := csInf_le hQb hsQ
      have hst : t = y := le_antisymm ht.2 (this.trans hs.2)
      rw [hst, hφy] at h
      exact lt_irrefl _ h
  · have := intermediate_value_Icc hxy (hφ.mono (Icc_subset_Icc hpx hyq))
    rwa [hφx, hφy] at this
theorem exact_image (φ : ℝ → ℝ) {x y lo hi : ℝ} (hxy : x ≤ y)
    (hφ : ContinuousOn φ (Icc x y)) (hsub : Icc lo hi ⊆ φ '' Icc x y) (hlh : lo ≤ hi) :
    ∃ x' y', x ≤ x' ∧ x' ≤ y' ∧ y' ≤ y ∧ φ '' Icc x' y' = Icc lo hi := by
  obtain ⟨p, hp, hp'⟩ := hsub ⟨le_rfl, hlh⟩
  obtain ⟨q, hq, hq'⟩ := hsub ⟨hlh, le_rfl⟩
  rcases le_total p q with hpq | hqp
  · obtain ⟨x', y', h1, h2, h3, h4⟩ :=
      exact_image_aux φ hpq (hφ.mono (Icc_subset_Icc hp.1 hq.2)) hp' hq' hlh
    exact ⟨x', y', hp.1.trans h1, h2, h3.trans hq.2, h4⟩
  · have hψ : ContinuousOn (fun t => -φ t) (Icc q p) := (hφ.mono (Icc_subset_Icc hq.1 hp.2)).neg
    obtain ⟨x', y', h1, h2, h3, h4⟩ :=
      exact_image_aux (fun t => -φ t) hqp hψ (by simp [hq']) (by simp [hp']) (neg_le_neg hlh)
    refine ⟨x', y', hq.1.trans h1, h2, h3.trans hp.2, ?_⟩
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have : -φ t ∈ Icc (-hi) (-lo) := h4 ▸ ⟨t, ht, rfl⟩
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · intro hz
      have : -z ∈ (fun t => -φ t) '' Icc x' y' := h4 ▸ ⟨by linarith [hz.2], by linarith [hz.1]⟩
      obtain ⟨t, ht, ht'⟩ := this
      exact ⟨t, ht, by simpa using ht'⟩
def NP (G : ℝ → ℝ) (l r : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) : Prop :=
  p.1 ≤ p.2 ∧ (∀ i ≤ n, G^[i] '' Icc p.1 p.2 ⊆ Icc (l i) (r i)) ∧
    G^[n] '' Icc p.1 p.2 = Icc (l n) (r n)
theorem NP_step (G : ℝ → ℝ) (D : Set ℝ) (hG : ContinuousOn G D)
    (l r : ℕ → ℝ) (hlr : ∀ i, l i ≤ r i) (hD : ∀ i, Icc (l i) (r i) ⊆ D)
    (hcov : ∀ i, Icc (l (i+1)) (r (i+1)) ⊆ G '' Icc (l i) (r i)) (n : ℕ) (p : ℝ × ℝ)
    (hp : NP G l r n p) : ∃ p' : ℝ × ℝ, p.1 ≤ p'.1 ∧ p'.2 ≤ p.2 ∧ NP G l r (n+1) p' := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hc : ContinuousOn (G^[n+1]) (Icc p.1 p.2) := by
    apply iterate_continuousOn G D _ hG
    intro i hi t ht
    exact hD i (h2 i (by omega) ⟨t, ht, rfl⟩)
  have hsub : Icc (l (n+1)) (r (n+1)) ⊆ G^[n+1] '' Icc p.1 p.2 := by
    rw [Function.iterate_succ', Set.image_comp, h3]
    exact hcov n
  obtain ⟨x', y', hx1, hx2, hx3, hx4⟩ := exact_image _ h1 hc hsub (hlr _)
  refine ⟨(x', y'), hx1, hx3, hx2, ?_, hx4⟩
  intro i hi
  rcases Nat.lt_or_ge i (n+1) with h | h
  · exact (image_mono (Icc_subset_Icc hx1 hx3)).trans (h2 i (by omega))
  · have : i = n+1 := by omega
    subst this; exact hx4.le
theorem nested_exists (G : ℝ → ℝ) (D : Set ℝ) (hG : ContinuousOn G D)
    (l r : ℕ → ℝ) (hlr : ∀ i, l i ≤ r i) (hD : ∀ i, Icc (l i) (r i) ⊆ D)
    (hcov : ∀ i, Icc (l (i+1)) (r (i+1)) ⊆ G '' Icc (l i) (r i)) :
    ∃ lo hi : ℕ → ℝ, (∀ n, lo n ≤ lo (n+1)) ∧ (∀ n, hi (n+1) ≤ hi n) ∧
      ∀ n, NP G l r n (lo n, hi n) := by
  have step := NP_step G D hG l r hlr hD hcov
  choose! nxt hnxt using step
  let seq : ℕ → ℝ × ℝ := fun n => Nat.rec (l 0, r 0) (fun k q => nxt k q) n
  have hseq : ∀ n, NP G l r n (seq n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hlr 0, ?_, by simp [seq]⟩
      intro i hi
      have : i = 0 := by omega
      subst this; simp [seq]
    | succ n ih => exact (hnxt n (seq n) ih).2.2
  refine ⟨fun n => (seq n).1, fun n => (seq n).2, fun n => (hnxt n (seq n) (hseq n)).1,
    fun n => (hnxt n (seq n) (hseq n)).2.1, fun n => hseq n⟩
end ChaosAutobid.LiYorke
open Set Filter
namespace ChaosAutobid.LiYorke
theorem rat_in (lo hi : ℕ → ℝ) (hmono : ∀ n, lo n ≤ lo (n+1)) (hanti : ∀ n, hi (n+1) ≤ hi n)
    (δ : ℝ) (hδ : 0 < δ) (hgap : ∀ n, δ ≤ hi n - lo n) :
    ∃ q : ℚ, ∀ n, (q : ℝ) ∈ Icc (lo n) (hi n) := by
  have hm : Monotone lo := monotone_nat_of_le_succ hmono
  have ha : Antitone hi := antitone_nat_of_succ_le hanti
  have hle : ∀ n m, lo n ≤ hi m - δ := by
    intro n m
    have h1 := hm (le_max_left n m)
    have h2 := ha (le_max_right n m)
    have h3 := hgap (max n m)
    linarith
  have hbA : BddAbove (range lo) := ⟨hi 0 - δ, by rintro _ ⟨n, rfl⟩; exact hle n 0⟩
  have hbB : BddBelow (range hi) := ⟨lo 0 + δ, by rintro _ ⟨n, rfl⟩; linarith [hle 0 n]⟩
  have hLH : (⨆ n, lo n) + δ ≤ ⨅ n, hi n := by
    apply le_ciInf
    intro m
    have := ciSup_le (fun n => hle n m)
    linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (⨆ n, lo n) < ⨅ n, hi n by linarith)
  exact ⟨q, fun n => ⟨(le_ciSup hbA n).trans hq1.le, hq2.le.trans (ciInf_le hbB n)⟩⟩
theorem exists_shrinking (G : ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hG : ContinuousOn G (Icc a d)) (hA : Icc a d ⊆ G '' Icc a b) (hB : Icc a d ⊆ G '' Icc c d) :
    ∃ (u : ℕ → Bool) (lo hi : ℕ → ℝ), (∀ n, lo n ≤ lo (n+1)) ∧ (∀ n, hi (n+1) ≤ hi n) ∧
      (∀ n, NP G (fun i => if u i then c else a) (fun i => if u i then d else b) n (lo n, hi n)) ∧
      ∀ δ > 0, ∃ n, hi n - lo n < δ := by
  have hnest : ∀ s : ℕ → Bool, ∃ lo hi : ℕ → ℝ, (∀ n, lo n ≤ lo (n+1)) ∧ (∀ n, hi (n+1) ≤ hi n) ∧
      ∀ n, NP G (fun i => if s i then c else a) (fun i => if s i then d else b) n (lo n, hi n) := by
    intro s
    apply nested_exists G (Icc a d) hG
    · intro i; by_cases h : s i <;> simp [h, hab, hcd]
    · intro i; by_cases h : s i <;> simp [h] <;> intro x hx <;> constructor <;> linarith [hx.1, hx.2]
    · intro i
      have h1 : Icc (if s (i+1) = true then c else a) (if s (i+1) = true then d else b) ⊆ Icc a d := by
        by_cases h : s (i+1) <;> simp [h] <;> intro x hx <;> constructor <;> linarith [hx.1, hx.2]
      refine h1.trans ?_
      by_cases h : s i <;> simp [h] <;> assumption
  choose LO HI hmo han hnp using hnest
  by_contra hcon
  push Not at hcon
  have hq : ∀ s : ℕ → Bool, ∃ q : ℚ, ∀ n, (q : ℝ) ∈ Icc (LO s n) (HI s n) := by
    intro s
    obtain ⟨δ, hδ, hgap⟩ := hcon s (LO s) (HI s) (hmo s) (han s) (hnp s)
    exact rat_in _ _ (hmo s) (han s) δ hδ hgap
  choose Q hQ using hq
  have hinj : Function.Injective Q := by
    intro s s' hss
    funext i
    by_contra hne
    have h1 : G^[i] (Q s : ℝ) ∈ Icc (if s i then c else a) (if s i then d else b) :=
      (hnp s i).2.1 i le_rfl ⟨_, hQ s i, rfl⟩
    have h2 : G^[i] (Q s' : ℝ) ∈ Icc (if s' i then c else a) (if s' i then d else b) :=
      (hnp s' i).2.1 i le_rfl ⟨_, hQ s' i, rfl⟩
    rw [← hss] at h2
    cases hs : s i <;> cases hs' : s' i <;> simp_all <;> linarith
  exact not_countable_nat_bool hinj.countable
def st : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t+1 => if (st t).2 + 1 < 2 * (st t).1 + 4 then ((st t).1, (st t).2 + 1) else ((st t).1 + 1, 0)
theorem st_succ (t : ℕ) : st (t+1) =
    if (st t).2 + 1 < 2 * (st t).1 + 4 then ((st t).1, (st t).2 + 1) else ((st t).1 + 1, 0) := rfl
theorem st_inv (t : ℕ) : (st t).2 < 2 * (st t).1 + 4 ∧ (st t).1 ≤ t := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    rw [st_succ]
    split_ifs with h
    · simp only; omega
    · simp only; omega
theorem st_add (t j : ℕ) (h : st t = (j, 0)) : ∀ k < 2*j+4, st (t + k) = (j, k) := by
  intro k
  induction k with
  | zero => intro _; simpa using h
  | succ k ih =>
    intro hk
    rw [← add_assoc, st_succ, ih (by omega)]
    simp only
    rw [if_pos (by omega)]
theorem st_exists (j : ℕ) : ∃ t, st t = (j, 0) := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + (2*j+3) + 1, ?_⟩
    rw [st_succ, st_add t j ht (2*j+3) (by omega)]
    simp only
    rw [if_neg (by omega)]
def blockSet (G : ℝ → ℝ) (lo hi : ℕ → ℝ) (a b c d : ℝ) (ω : ℕ → Bool) (p : ℕ × ℕ) : Set ℝ :=
  if p.2 ≤ p.1 then G^[p.2] '' Icc (lo p.1) (hi p.1)
  else if p.2 = p.1 + 1 then Icc c d
  else if p.2 ≤ 2 * p.1 + 2 then Icc a b
  else if ω (p.1.unpair.1) then Icc c d else Icc a b
theorem scrambled_of_horseshoe (G : ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hG : ContinuousOn G (Icc a d)) (hA : Icc a d ⊆ G '' Icc a b) (hB : Icc a d ⊆ G '' Icc c d) :
    ∃ S : Set ℝ, S ⊆ Icc a d ∧ ¬ S.Countable ∧
      (∀ p ∈ S, p ∉ Function.periodicPts G) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (∃ δ > (0:ℝ), ∃ᶠ t in atTop, δ ≤ |G^[t] p - G^[t] q|) ∧
        (∀ δ > (0:ℝ), ∃ᶠ t in atTop, |G^[t] p - G^[t] q| < δ)) ∧
      (∀ p ∈ S, ∀ q ∈ Function.periodicPts G,
        ∃ δ > (0:ℝ), ∃ᶠ t in atTop, δ ≤ |G^[t] p - G^[t] q|) := by
  obtain ⟨u, lo, hi, hmono, hanti, hNP, hshrink⟩ := exists_shrinking G hab hbc hcd hG hA hB
  set L : ℕ → ℝ := fun i => if u i then c else a with hL
  set R : ℕ → ℝ := fun i => if u i then d else b with hR
  have hAd : Icc a b ⊆ Icc a d := Icc_subset_Icc le_rfl (hbc.le.trans hcd)
  have hBd : Icc c d ⊆ Icc a d := Icc_subset_Icc (hab.trans hbc.le) le_rfl
  have hLR : ∀ i, Icc (L i) (R i) = Icc a b ∨ Icc (L i) (R i) = Icc c d := by
    intro i; by_cases h : u i <;> simp [hL, hR, h]
  have hfull : ∀ X : Set ℝ, (X = Icc a b ∨ X = Icc c d) → Icc a d ⊆ G '' X := by
    rintro X (rfl | rfl)
    · exact hA
    · exact hB
  have hsubd : ∀ X : Set ℝ, (X = Icc a b ∨ X = Icc c d) → X ⊆ Icc a d := by
    rintro X (rfl | rfl)
    · exact hAd
    · exact hBd
  set C : (ℕ → Bool) → ℕ → Set ℝ := fun ω t => blockSet G lo hi a b c d ω (st t) with hC
  have hpiece : ∀ ω j k, k ≤ j → blockSet G lo hi a b c d ω (j, k) = G^[k] '' Icc (lo j) (hi j) := by
    intro ω j k hk; simp [blockSet, hk]
  have hfullset : ∀ ω j k, j < k →
      blockSet G lo hi a b c d ω (j, k) = Icc a b ∨ blockSet G lo hi a b c d ω (j, k) = Icc c d := by
    intro ω j k hk
    simp only [blockSet]
    rw [if_neg (by omega)]
    split_ifs <;> simp
  have hpiece_sub : ∀ j k, k ≤ j → G^[k] '' Icc (lo j) (hi j) ⊆ Icc (L k) (R k) :=
    fun j k hk => (hNP j).2.1 k hk
  have hLRd : ∀ k, Icc (L k) (R k) ⊆ Icc a d := fun k => hsubd _ (hLR k)
  have hCsub : ∀ ω t, C ω t ⊆ Icc a d := by
    intro ω t
    simp only [hC]
    rcases h : st t with ⟨j, k⟩
    rcases le_or_gt k j with hk | hk
    · rw [hpiece ω j k hk]; exact (hpiece_sub j k hk).trans (hLRd k)
    · exact hsubd _ (hfullset ω j k hk)
  have hcontpiece : ∀ j k, k ≤ j → ContinuousOn (G^[k]) (Icc (lo j) (hi j)) := by
    intro j k hk
    apply iterate_continuousOn G (Icc a d) _ hG
    intro i hi' x hx
    exact hLRd i (hpiece_sub j i (by omega) ⟨x, hx, rfl⟩)
  have hCcpt : ∀ ω t, IsCompact (C ω t) := by
    intro ω t
    simp only [hC]
    rcases h : st t with ⟨j, k⟩
    rcases le_or_gt k j with hk | hk
    · rw [hpiece ω j k hk]; exact isCompact_Icc.image_of_continuousOn (hcontpiece j k hk)
    · rcases hfullset ω j k hk with h | h <;> rw [h] <;> exact isCompact_Icc
  have hCne : ∀ ω t, (C ω t).Nonempty := by
    intro ω t
    simp only [hC]
    rcases h : st t with ⟨j, k⟩
    rcases le_or_gt k j with hk | hk
    · rw [hpiece ω j k hk]; exact (nonempty_Icc.2 (hNP j).1).image _
    · rcases hfullset ω j k hk with h | h <;> rw [h]
      · exact nonempty_Icc.2 hab
      · exact nonempty_Icc.2 hcd
  have hCcov : ∀ ω t, C ω (t+1) ⊆ G '' C ω t := by
    intro ω t
    have hsub1 := hCsub ω (t+1)
    simp only [hC] at hsub1 ⊢
    have hinv := st_inv t
    have hs := st_succ t
    rcases h : st t with ⟨j, k⟩
    rw [h] at hinv hs
    simp only at hinv hs
    rcases lt_or_ge k j with hk | hk
    · rw [hs, if_pos (by omega), hpiece ω j (k+1) (by omega), hpiece ω j k hk.le,
        Function.iterate_succ', Set.image_comp]
    · have hfullC : blockSet G lo hi a b c d ω (j, k) = Icc a b ∨
          blockSet G lo hi a b c d ω (j, k) = Icc c d := by
        rcases eq_or_lt_of_le hk with h' | h'
        · subst h'; rw [hpiece ω j j le_rfl, (hNP j).2.2]; exact hLR j
        · exact hfullset ω j k h'
      exact hsub1.trans (hfull _ hfullC)
  have hX : ∀ ω, ∃ x, ∀ t, G^[t] x ∈ C ω t := fun ω =>
    chain_exists G (Icc a d) hG (C ω) (hCcpt ω) (hCsub ω) (hCne ω) (hCcov ω)
  choose X hXmem using hX
  have hmem : ∀ ω t j k, st t = (j, k) → G^[t] (X ω) ∈ blockSet G lo hi a b c d ω (j, k) := by
    intro ω t j k h
    have := hXmem ω t
    simp only [hC, h] at this
    exact this
  have hstart : ∀ ω t j, st t = (j, 0) → G^[t] (X ω) ∈ Icc (lo j) (hi j) := by
    intro ω t j h
    have := hmem ω t j 0 h
    rwa [hpiece ω j 0 (by omega), Function.iterate_zero, Set.image_id] at this
  have hBtime : ∀ ω t j, st t = (j, 0) → G^[t + (j+1)] (X ω) ∈ Icc c d := by
    intro ω t j h
    have := hmem ω _ j (j+1) (st_add t j h (j+1) (by omega))
    simpa [blockSet] using this
  have hAtime : ∀ ω t j N, st t = (j, 0) → 1 ≤ N → N ≤ j + 1 →
      G^[t + (j+1+N)] (X ω) ∈ Icc a b := by
    intro ω t j N h h1 h2
    have := hmem ω _ j (j+1+N) (st_add t j h (j+1+N) (by omega))
    simp only [blockSet] at this
    rwa [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at this
  have hDtime : ∀ ω t j, st t = (j, 0) →
      G^[t + (2*j+3)] (X ω) ∈ (if ω (j.unpair.1) then Icc c d else Icc a b) := by
    intro ω t j h
    have := hmem ω _ j (2*j+3) (st_add t j h (2*j+3) (by omega))
    simp only [blockSet] at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
  have hsep_ab : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc c d → c - b ≤ |x - y| := by
    intro x y hx hy
    rw [abs_sub_comm]; exact le_trans (by linarith [hx.2, hy.1]) (le_abs_self _)
  have hsep : ∀ ω ω' (k0 : ℕ), ω k0 ≠ ω' k0 → ∀ M, ∃ n ≥ M,
      c - b ≤ |G^[n] (X ω) - G^[n] (X ω')| := by
    intro ω ω' k0 hk M
    obtain ⟨t, ht⟩ := st_exists (Nat.pair k0 M)
    have hjt := (st_inv t).2
    rw [ht] at hjt
    have hMj := Nat.right_le_pair k0 M
    refine ⟨t + (2 * Nat.pair k0 M + 3), by simp only at hjt; omega, ?_⟩
    have h1 := hDtime ω t _ ht
    have h2 := hDtime ω' t _ ht
    rw [Nat.unpair_pair] at h1 h2
    simp only at h1 h2
    cases hw : ω k0 <;> cases hw' : ω' k0 <;> rw [hw] at hk h1 <;> rw [hw'] at hk h2 <;>
      simp at hk h1 h2
    · exact hsep_ab _ _ h1 h2
    · rw [abs_sub_comm]; exact hsep_ab _ _ h2 h1
  have hinj : Function.Injective X := by
    intro ω ω' h
    funext k0
    by_contra hk
    obtain ⟨n, -, hn⟩ := hsep ω ω' k0 hk 0
    rw [h, sub_self, abs_zero] at hn
    linarith
  have hper : ∀ ω, ∀ q ∈ Function.periodicPts G,
      ∃ δ > (0:ℝ), ∃ᶠ t in atTop, δ ≤ |G^[t] (X ω) - G^[t] q| := by
    intro ω q hq
    obtain ⟨N, hN, hqN⟩ := hq
    refine ⟨(c - b) / 2, by linarith, Filter.frequently_atTop.2 fun M => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ := st_exists (max N M)
    have hjt := (st_inv t).2
    rw [ht] at hjt
    simp only at hjt
    have hB := hBtime ω t _ ht
    have hA := hAtime ω t _ N ht hN (by omega)
    have e1 := hcon (t + (max N M + 1)) (by omega)
    have e2 := hcon (t + (max N M + 1 + N)) (by omega)
    have hq' : G^[t + (max N M + 1 + N)] q = G^[t + (max N M + 1)] q := by
      rw [← add_assoc, Function.iterate_add_apply, hqN.eq]
    rw [hq'] at e2
    rw [abs_sub_lt_iff] at e1 e2
    linarith [hB.1, hA.2]
  refine ⟨range X, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    have := hXmem ω 0
    exact hCsub ω 0 (by simpa using this)
  · intro hS
    have := hS.to_subtype
    have : Function.Injective (Set.rangeFactorization X) := fun a b h =>
      hinj (congrArg Subtype.val h)
    exact not_countable_nat_bool this.countable
  · rintro _ ⟨ω, rfl⟩ hp
    obtain ⟨δ, hδ, hfr⟩ := hper ω _ hp
    obtain ⟨n, hn⟩ := hfr.exists
    rw [sub_self, abs_zero] at hn
    linarith
  · rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩ hne
    have hωne : ω ≠ ω' := fun h => hne (h ▸ rfl)
    obtain ⟨k0, hk0⟩ := Function.ne_iff.1 hωne
    refine ⟨⟨c - b, by linarith, Filter.frequently_atTop.2 (hsep ω ω' k0 hk0)⟩, ?_⟩
    intro δ hδ
    obtain ⟨n0, hn0⟩ := hshrink δ hδ
    refine Filter.frequently_atTop.2 fun M => ?_
    obtain ⟨t, ht⟩ := st_exists (max n0 M)
    have hjt := (st_inv t).2
    rw [ht] at hjt
    simp only at hjt
    refine ⟨t, by omega, ?_⟩
    have h1 := hstart ω t _ ht
    have h2 := hstart ω' t _ ht
    have hm : lo n0 ≤ lo (max n0 M) := monotone_nat_of_le_succ hmono (le_max_left _ _)
    have ha : hi (max n0 M) ≤ hi n0 := antitone_nat_of_succ_le hanti (le_max_left _ _)
    rw [abs_sub_lt_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rintro _ ⟨ω, rfl⟩ q hq
    exact hper ω q hq
end ChaosAutobid.LiYorke
open Set Filter Topology
namespace ChaosAutobid.LiYorke
theorem exists_right (f : ℝ → ℝ) {α β : ℝ} (hαβ : α < β) (hf : ContinuousAt f α) {U : Set ℝ}
    (hU : IsOpen U) (hfU : f α ∈ U) : ∃ t ∈ Ioo α β, f t ∈ U := by
  have h1 : f ⁻¹' U ∈ 𝓝 α := hf (hU.mem_nhds hfU)
  have h1' : ∀ᶠ t in 𝓝[>] α, t ∈ f ⁻¹' U := nhdsWithin_le_nhds h1
  have h2 : ∀ᶠ t in 𝓝[>] α, t ∈ f ⁻¹' U ∧ t ∈ Ioo α β := h1'.and (Ioo_mem_nhdsGT hαβ)
  obtain ⟨t, ht1, ht2⟩ := h2.exists
  exact ⟨t, ht2, ht1⟩
theorem exists_left (f : ℝ → ℝ) {α β : ℝ} (hαβ : β < α) (hf : ContinuousAt f α) {U : Set ℝ}
    (hU : IsOpen U) (hfU : f α ∈ U) : ∃ t ∈ Ioo β α, f t ∈ U := by
  have h1 : f ⁻¹' U ∈ 𝓝 α := hf (hU.mem_nhds hfU)
  have h1' : ∀ᶠ t in 𝓝[<] α, t ∈ f ⁻¹' U := nhdsWithin_le_nhds h1
  have h2 : ∀ᶠ t in 𝓝[<] α, t ∈ f ⁻¹' U ∧ t ∈ Ioo β α := h1'.and (Ioo_mem_nhdsLT hαβ)
  obtain ⟨t, ht1, ht2⟩ := h2.exists
  exact ⟨t, ht2, ht1⟩
theorem period3_orient (F : ℝ → ℝ) (x : ℝ) (h3 : Function.minimalPeriod F x = 3) :
    ∃ p q r, p < q ∧ q < r ∧ (p = x ∨ p = F x ∨ p = F (F x)) ∧
      ((F p = q ∧ F q = r ∧ F r = p) ∨ (F p = r ∧ F r = q ∧ F q = p)) := by
  have hper : F^[3] x = x := by
    have := Function.iterate_minimalPeriod (f := F) (x := x); rwa [h3] at this
  have hF3 : F (F (F x)) = x := hper
  have h01 : F x ≠ x := by
    intro h
    have : Function.minimalPeriod F x = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 h
    omega
  have h02 : F (F x) ≠ x := by
    intro h
    have hp : Function.IsPeriodicPt F 2 x := h
    have := hp.minimalPeriod_dvd
    rw [h3] at this
    omega
  have h12 : F x ≠ F (F x) := by
    intro h
    apply h01
    calc F x = F (F x) := h
      _ = F (F (F x)) := congrArg F h
      _ = x := hF3
  rcases lt_trichotomy x (F x) with a | a | a
  · rcases lt_trichotomy (F x) (F (F x)) with b | b | b
    · exact ⟨x, F x, F (F x), a, b, Or.inl rfl, Or.inl ⟨rfl, rfl, hF3⟩⟩
    · exact absurd b h12
    · rcases lt_trichotomy x (F (F x)) with c | c | c
      · exact ⟨x, F (F x), F x, c, b, Or.inl rfl, Or.inr ⟨rfl, rfl, hF3⟩⟩
      · exact absurd c.symm h02
      · exact ⟨F (F x), x, F x, c, a, Or.inr (Or.inr rfl), Or.inl ⟨hF3, rfl, rfl⟩⟩
  · exact absurd a.symm h01
  · rcases lt_trichotomy (F x) (F (F x)) with b | b | b
    · rcases lt_trichotomy x (F (F x)) with c | c | c
      · exact ⟨F x, x, F (F x), a, c, Or.inr (Or.inl rfl), Or.inr ⟨rfl, hF3, rfl⟩⟩
      · exact absurd c.symm h02
      · exact ⟨F x, F (F x), x, b, c, Or.inr (Or.inl rfl), Or.inl ⟨rfl, hF3, rfl⟩⟩
    · exact absurd b h12
    · exact ⟨F (F x), F x, x, b, a, Or.inr (Or.inr rfl), Or.inr ⟨hF3, rfl, rfl⟩⟩
theorem horseshoe_of_period3 (F : ℝ → ℝ) (hF : Continuous F) (x : ℝ)
    (h3 : Function.minimalPeriod F x = 3) :
    ∃ a b c d, (x < a ∨ F x < a ∨ F (F x) < a) ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      Icc a d ⊆ F^[2] '' Icc a b ∧ Icc a d ⊆ F^[2] '' Icc c d := by
  set H : ℝ → ℝ := F^[2] with hHdef
  have hH : Continuous H := hF.iterate 2
  have hHapp : ∀ t, H t = F (F t) := fun t => rfl
  obtain ⟨p, q, r, hpq, hqr, hpx, hor⟩ := period3_orient F x h3
  have hlt : ∀ t, p < t → (x < t ∨ F x < t ∨ F (F x) < t) := by
    intro t ht
    rcases hpx with h | h | h <;> subst h <;> simp [ht]
  rcases hor with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · 
    obtain ⟨pm, hpm, hpm'⟩ := intermediate_value_Icc' hqr.le hF.continuousOn
      (show q ∈ Icc (F r) (F q) by rw [e2, e3]; exact ⟨hpq.le, hqr.le⟩)
    have hpmq : q < pm := lt_of_le_of_ne hpm.1 (by rintro rfl; rw [e2] at hpm'; exact hqr.ne' hpm')
    have hpmr : pm < r := lt_of_le_of_ne hpm.2 (by rintro rfl; rw [e3] at hpm'; exact hpq.ne hpm')
    have Hq : H q = p := by rw [hHapp, e2, e3]
    have Hpm : H pm = r := by rw [hHapp, hpm', e2]
    have Hr : H r = q := by rw [hHapp, e3, e1]
    obtain ⟨b', hb', hb'2⟩ := exists_right (fun t => H t - t) hpmq (hH.sub continuous_id).continuousAt
      isOpen_Iio (show H q - q ∈ Iio 0 by simp [Hq]; linarith)
    simp only [mem_Iio] at hb'2
    obtain ⟨w', hw', hw'2⟩ := exists_left H hpmr hH.continuousAt isOpen_Iio
      (show H r ∈ Iio b' by rw [Hr]; exact hb'.1)
    obtain ⟨p', hp', hp'2⟩ := exists_left H hb'.2 hH.continuousAt isOpen_Ioi
      (show H pm ∈ Ioi w' by rw [Hpm]; exact hw'.2)
    obtain ⟨p'', hp'', hp''2⟩ := exists_right H hw'.1 hH.continuousAt isOpen_Ioi
      (show H pm ∈ Ioi w' by rw [Hpm]; exact hw'.2)
    simp only [mem_Iio, mem_Ioi] at hw'2 hp'2 hp''2
    refine ⟨b', p', p'', w', hlt b' (by linarith [hb'.1]), hp'.1.le, by linarith [hp'.2, hp''.1],
      hp''.2.le, ?_, ?_⟩
    · intro t ht
      exact intermediate_value_Icc hp'.1.le hH.continuousOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht
      exact intermediate_value_Icc' hp''.2.le hH.continuousOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · 
    obtain ⟨p0, hp0, hp0'⟩ := intermediate_value_Icc' hpq.le hF.continuousOn
      (show q ∈ Icc (F q) (F p) by rw [e3, e1]; exact ⟨hpq.le, hqr.le⟩)
    have hp0p : p < p0 := lt_of_le_of_ne hp0.1 (by rintro rfl; rw [e1] at hp0'; exact hqr.ne' hp0')
    have hp0q : p0 < q := lt_of_le_of_ne hp0.2 (by rintro rfl; rw [e3] at hp0'; exact hpq.ne hp0')
    have Hp0 : H p0 = p := by rw [hHapp, hp0', e3]
    have Hp : H p = q := by rw [hHapp, e1, e2]
    have Hq : H q = r := by rw [hHapp, e3, e1]
    obtain ⟨e', he', he'2⟩ := exists_left (fun t => H t - t) hp0q (hH.sub continuous_id).continuousAt
      isOpen_Ioi (show H q - q ∈ Ioi 0 by simp [Hq]; linarith)
    simp only [mem_Ioi] at he'2
    obtain ⟨w', hw', hw'2⟩ := exists_right H hp0p hH.continuousAt isOpen_Ioi
      (show H p ∈ Ioi e' by rw [Hp]; exact he'.2)
    obtain ⟨p'', hp'', hp''2⟩ := exists_left H hw'.2 hH.continuousAt isOpen_Iio
      (show H p0 ∈ Iio w' by rw [Hp0]; exact hw'.1)
    obtain ⟨p', hp', hp'2⟩ := exists_right H he'.1 hH.continuousAt isOpen_Iio
      (show H p0 ∈ Iio w' by rw [Hp0]; exact hw'.1)
    simp only [mem_Iio, mem_Ioi] at hw'2 hp'2 hp''2
    refine ⟨w', p'', p', e', hlt w' hw'.1, hp''.1.le, by linarith [hp''.2, hp'.1],
      hp'.2.le, ?_, ?_⟩
    · intro t ht
      exact intermediate_value_Icc' hp''.1.le hH.continuousOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht
      exact intermediate_value_Icc hp'.2.le hH.continuousOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
theorem freq_sq (P : ℕ → Prop) (h : ∃ᶠ n in atTop, P (2 * n)) : ∃ᶠ t in atTop, P t := by
  rw [Filter.frequently_atTop] at h ⊢
  intro M
  obtain ⟨n, hn, hP⟩ := h M
  exact ⟨2 * n, by omega, hP⟩
theorem periodicPts_sq {F : ℝ → ℝ} {x : ℝ} (h : x ∈ Function.periodicPts F) :
    x ∈ Function.periodicPts (F^[2]) := by
  obtain ⟨N, hN, hx⟩ := h
  refine ⟨N, hN, ?_⟩
  have : Function.IsPeriodicPt F (N * 2) x := hx.mul_const 2
  show (F^[2])^[N] x = x
  rw [← Function.iterate_mul, mul_comm]; exact this
theorem liYorke_of_sq (F : ℝ → ℝ) (J : Set ℝ) (hmaps : MapsTo F J J)
    (hper : ∀ t : ℕ, 0 < t → ∃ x ∈ J, Function.minimalPeriod F x = t)
    (S : Set ℝ) (hSJ : S ⊆ J) (hS : ¬ S.Countable)
    (hS1 : ∀ p ∈ S, p ∉ Function.periodicPts (F^[2]))
    (hS2 : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (∃ δ > (0:ℝ), ∃ᶠ t in atTop, δ ≤ |(F^[2])^[t] p - (F^[2])^[t] q|) ∧
        (∀ δ > (0:ℝ), ∃ᶠ t in atTop, |(F^[2])^[t] p - (F^[2])^[t] q| < δ))
    (hS3 : ∀ p ∈ S, ∀ q ∈ Function.periodicPts (F^[2]),
        ∃ δ > (0:ℝ), ∃ᶠ t in atTop, δ ≤ |(F^[2])^[t] p - (F^[2])^[t] q|) :
    LiYorkeChaotic F J := by
  have hit : ∀ n : ℕ, (F^[2])^[n] = F^[2 * n] := fun n => (Function.iterate_mul F 2 n).symm
  refine ⟨hmaps, hper, S, hSJ, hS, fun p hp hpp => hS1 p hp (periodicPts_sq hpp), ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨⟨δ, hδ, h1⟩, h2⟩ := hS2 p hp q hq hpq
    refine ⟨⟨δ, hδ, freq_sq (fun t => δ ≤ |F^[t] p - F^[t] q|) ?_⟩, fun δ hδ =>
      freq_sq (fun t => |F^[t] p - F^[t] q| < δ) ?_⟩
    · simpa only [hit] using h1
    · simpa only [hit] using h2 δ hδ
  · intro p hp q _ hq
    obtain ⟨δ, hδ, h1⟩ := hS3 p hp q (periodicPts_sq hq)
    exact ⟨δ, hδ, freq_sq (fun t => δ ≤ |F^[t] p - F^[t] q|) (by simpa only [hit] using h1)⟩
end ChaosAutobid.LiYorke
open Set Filter
namespace ChaosAutobid.LiYorke
open ChaosAutobid ChaosAutobid.Diag
theorem f9_continuous (v η : ℝ) : Continuous (f9 v η) := by unfold f9; fun_prop
theorem hasPrimePeriod_iff (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    Devaney.HasPrimePeriod f x n ↔ (0 < n ∧ Function.minimalPeriod f x = n) := by
  constructor
  · rintro ⟨hn, hx, hm⟩
    refine ⟨hn, ?_⟩
    have hp : Function.IsPeriodicPt f n x := hx
    have h1 := Function.IsPeriodicPt.minimalPeriod_pos hn hp
    have h2 := Function.IsPeriodicPt.minimalPeriod_le hn hp
    by_contra hne
    exact hm _ h1 (lt_of_le_of_ne h2 hne) Function.iterate_minimalPeriod
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_, ?_⟩
    · rw [← hm]; exact Function.iterate_minimalPeriod
    · intro m hm0 hmn hx
      have := Function.IsPeriodicPt.minimalPeriod_le hm0 (show Function.IsPeriodicPt f m x from hx)
      omega
theorem iter_congr (F G : ℝ → ℝ) (J : Set ℝ) (hEq : ∀ x ∈ J, F x = G x) (hG : MapsTo G J J) :
    ∀ n, ∀ x ∈ J, F^[n] x = G^[n] x ∧ G^[n] x ∈ J := by
  intro n
  induction n with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ n ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, hEq _ h2]
    exact ⟨rfl, hG h2⟩
theorem liYorke_congr (F G : ℝ → ℝ) (J : Set ℝ) (hEq : ∀ x ∈ J, F x = G x) (hG : MapsTo G J J)
    (h : LiYorkeChaotic G J) : LiYorkeChaotic F J := by
  obtain ⟨_, hp, S, hSJ, hS, h1, h2, h3⟩ := h
  have hit := iter_congr F G J hEq hG
  have hpp : ∀ x ∈ J, ∀ n, Function.IsPeriodicPt F n x ↔ Function.IsPeriodicPt G n x := by
    intro x hx n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, (hit n x hx).1]
  have hper : ∀ x ∈ J, (x ∈ Function.periodicPts F ↔ x ∈ Function.periodicPts G) := by
    intro x hx
    simp only [Function.mem_periodicPts, hpp x hx]
  refine ⟨fun x hx => (hEq x hx) ▸ hG hx, ?_, S, hSJ, hS, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, hxt⟩ := hp t ht
    refine ⟨x, hx, ?_⟩
    rw [← hxt]
    exact Function.minimalPeriod_eq_minimalPeriod_iff.2 (hpp x hx)
  · intro p hpS hpF
    exact h1 p hpS ((hper p (hSJ hpS)).1 hpF)
  · intro p hpS q hqS hpq
    have ep : ∀ t, F^[t] p = G^[t] p := fun t => (hit t p (hSJ hpS)).1
    have eq : ∀ t, F^[t] q = G^[t] q := fun t => (hit t q (hSJ hqS)).1
    simp only [ep, eq]
    exact h2 p hpS q hqS hpq
  · intro p hpS q hqJ hq
    have ep : ∀ t, F^[t] p = G^[t] p := fun t => (hit t p (hSJ hpS)).1
    have eq : ∀ t, F^[t] q = G^[t] q := fun t => (hit t q hqJ).1
    simp only [ep, eq]
    exact h3 p hpS q hqJ ((hper q hqJ).1 hq)
theorem f9_neg (v η : ℝ) (hv : 1 < v) (hη : 0 < η) (t : ℝ) (ht : t < 0) :
    f9 v η t < t := by
  unfold f9
  have h1 : 0 < η * (v - t) := by
    apply mul_pos hη; linarith
  have h2 : 1 < Real.exp (η * (v - t)) := Real.one_lt_exp_iff.2 h1
  nlinarith
theorem f9_iter_neg (v η : ℝ) (hv : 1 < v) (hη : 0 < η) (t : ℝ) (ht : t < 0) :
    ∀ n, 0 < n → (f9 v η)^[n] t < t := by
  have h : ∀ n, (f9 v η)^[n] t ≤ t := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (f9_neg v η hv hη _ (lt_of_le_of_lt ih ht)).le.trans ih
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact lt_of_lt_of_le (f9_neg v η hv hη _ (lt_of_le_of_lt (h k) ht)) (h k)
theorem minimalPeriod_map9_f9 (v : ℝ) (hv : 1 < v) (η x : ℝ) (hx : 0 < x) :
    Function.minimalPeriod (map9 v hv η) x = Function.minimalPeriod (f9 v η) x := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.2
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, (map9_iter_eq v hv η x hx n).1]
theorem f9_periods (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∀ t : ℕ, 0 < t → ∃ x ∈ Ioi (0:ℝ), Function.minimalPeriod (f9 v η) x = t := by
  have hη1 : 1 ≤ η := le_trans (le_max_left _ _) hη
  have hη0 : 0 < η := by linarith
  obtain ⟨m, hm, h3⟩ := period3_minimalPeriod v hv η hη
  have hm0 : 0 < m := by linarith [hm.1]
  rw [minimalPeriod_map9_f9 v hv η m hm0] at h3
  have hP3 : ∃ x, Devaney.HasPrimePeriod (f9 v η) x 3 :=
    ⟨m, (hasPrimePeriod_iff _ _ _).2 ⟨by norm_num, h3⟩⟩
  intro t ht
  rcases Nat.lt_or_ge t 2 with h1 | h2
  · have : t = 1 := by omega
    subst this
    refine ⟨v, by simp; linarith, ?_⟩
    apply Function.minimalPeriod_eq_one_iff_isFixedPt.2
    show f9 v η v = v
    unfold f9; simp
  · obtain ⟨x, hx⟩ := Devaney.period_three_implies_all_periods (f9 v η) (f9_continuous v η) hP3 t ht
    have hx' := hx
    obtain ⟨-, hxt, hmin⟩ := hx'
    refine ⟨x, ?_, ((hasPrimePeriod_iff _ _ _).1 hx).2⟩
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · exact absurd hxt (f9_iter_neg v η hv hη0 x hneg t ht).ne
    · exfalso
      apply hmin 1 one_pos (by omega)
      subst hzero; show f9 v η 0 = 0; unfold f9; simp
    · exact hpos
theorem f9_liYorke (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    LiYorkeChaotic (f9 v η) (Ioi 0) := by
  obtain ⟨m, hm, h3⟩ := period3_minimalPeriod v hv η hη
  have hm0 : 0 < m := by linarith [hm.1]
  rw [minimalPeriod_map9_f9 v hv η m hm0] at h3
  obtain ⟨a, b, c, d, hpos, hab, hbc, hcd, hA, hB⟩ :=
    horseshoe_of_period3 (f9 v η) (f9_continuous v η) m h3
  have ha : 0 < a := by
    have h1 := f9_pos v η m hm0
    have h2 := f9_pos v η _ h1
    rcases hpos with h | h | h <;> linarith
  obtain ⟨S, hSsub, hS, h1, h2, h3'⟩ := scrambled_of_horseshoe ((f9 v η)^[2]) hab hbc hcd
    ((f9_continuous v η).iterate 2).continuousOn hA hB
  exact liYorke_of_sq (f9 v η) (Ioi 0) (fun t ht => f9_pos v η t ht) (f9_periods v hv η hη) S
    (fun t ht => lt_of_lt_of_le ha (hSsub ht).1) hS h1 h2 h3'
end ChaosAutobid.LiYorke
open ChaosAutobid ChaosAutobid.Diag ChaosAutobid.LiYorke in
theorem solution (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    (instance9 v hv).toSystem.IsSymmetric ∧
    (∀ m : ℝ, 0 < m →
      (instance9 v hv).toSystem.entropicStep η (fun _ => m) = fun _ => map9 v hv η m) ∧
    (∀ m : ℝ, 0 < m → map9 v hv η m = m * Real.exp (η * (v - m))) ∧
    LiYorkeChaotic (map9 v hv η) (Set.Ioi 0) := by
  refine ⟨?_, fun m hm => entropicStep9_diag v hv η m hm, fun m hm => map9_eq v hv η m hm, ?_⟩
  · intro m hm i i'
    rw [instance9_utility_diag v hv m hm i, instance9_utility_diag v hv m hm i']
  · exact liYorke_congr (map9 v hv η) (f9 v η) (Set.Ioi 0)
      (fun x hx => map9_eq_f9 v hv η x hx) (fun t ht => f9_pos v η t ht) (f9_liYorke v hv η hη)
