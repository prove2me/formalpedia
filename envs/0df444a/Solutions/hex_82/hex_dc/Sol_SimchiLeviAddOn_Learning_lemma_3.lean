-- Prove2me | solution 1 for SimchiLeviAddOn.Learning.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:33:10.337365+00:00
-- url     : https://prove2.me/submissions/bd41d419-aad6-4952-b261-1cc91b2fb8ad

import Definitions.hex_c2.hex_d1.Def_SimchiLeviAddOn_Learning_Offline

open scoped BigOperators
open SimchiLeviAddOn.Learning

namespace L3

lemma cmp_sum {ι : Type*} (U V : Finset ι) (f : ι → ℝ) (hc : U.card ≤ V.card)
    (hle : ∀ x ∈ U, ∀ y ∈ V, f x ≤ f y) (hV : ∀ y ∈ V, 0 ≤ f y) : ∑ x ∈ U, f x ≤ ∑ y ∈ V, f y := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simpa using Finset.sum_nonneg hV
  obtain ⟨c, hc1, hc2⟩ := U.exists_max_image f ⟨x0, hx0⟩
  by_cases hf : f c < 0
  · calc ∑ x ∈ U, f x ≤ 0 := Finset.sum_nonpos (fun x hx => (hc2 x hx).trans hf.le)
      _ ≤ _ := Finset.sum_nonneg hV
  push_neg at hf
  calc ∑ x ∈ U, f x ≤ U.card • f c := Finset.sum_le_card_nsmul _ _ _ hc2
    _ ≤ V.card • f c := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hf
    _ ≤ ∑ y ∈ V, f y := Finset.card_nsmul_le_sum _ _ _ (fun y hy => hle c hc1 y hy)

lemma greedy {M S : ℕ} (g : Fin M → ℝ) (σ : Equiv.Perm (Fin M))
    (hσ : ∀ i j : Fin M, i.val ≤ j.val → g (σ j) ≤ g (σ i)) (A : Finset (Fin M)) (hA : A.card ≤ S) :
    ∑ m ∈ A, g m ≤ ∑ m, if (0 < g m ∧ (σ.symm m).val < S) then g m else 0 := by
  classical
  set T := Finset.univ.filter (fun m : Fin M => (σ.symm m).val < S) with hT
  have hR : (∑ m, if (0 < g m ∧ (σ.symm m).val < S) then g m else 0) = ∑ m ∈ T, max (g m) 0 := by
    rw [hT, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h1 : (σ.symm m).val < S <;> by_cases h2 : 0 < g m <;> simp [h1, h2] <;>
      first | linarith | (rw [max_eq_left h2.le]) | (rw [max_eq_right (not_lt.1 h2)])
  rw [hR]
  have hpos : ∀ m, 0 ≤ max (g m) 0 := fun m => le_max_right _ _
  calc ∑ m ∈ A, g m ≤ ∑ m ∈ A, max (g m) 0 := Finset.sum_le_sum (fun m _ => le_max_left _ _)
    _ = ∑ m ∈ A ∩ T, max (g m) 0 + ∑ m ∈ A \ T, max (g m) 0 := by
        rw [Finset.sum_inter_add_sum_sdiff]
    _ ≤ ∑ m ∈ A ∩ T, max (g m) 0 + ∑ m ∈ T \ A, max (g m) 0 := by
        apply add_le_add_right
        rcases (A \ T).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
        · rw [he]; simpa using Finset.sum_nonneg (fun m _ => hpos m)
        apply cmp_sum
        · -- card
          have hx0' := hx0
          rw [Finset.mem_sdiff, hT, Finset.mem_filter] at hx0'
          have hSM : S ≤ M := by
            have := (σ.symm x0).isLt; push_neg at hx0'; have := hx0'.2 (Finset.mem_univ _); omega
          have hTc : T.card = S := by
            have : T = (Finset.univ.filter (fun i : Fin M => i.val < S)).map σ.toEmbedding := by
              ext m; simp [hT]
            rw [this, Finset.card_map, Fin.card_filter_val_lt]; omega
          have h1 := Finset.card_sdiff_add_card_inter A T
          have h2 := Finset.card_sdiff_add_card_inter T A
          rw [Finset.inter_comm] at h2
          omega
        · intro x hx y hy
          rw [Finset.mem_sdiff, hT, Finset.mem_filter] at hx hy
          have hx2 : S ≤ (σ.symm x).val := by
            by_contra h; exact hx.2 ⟨Finset.mem_univ _, by omega⟩
          have := hσ (σ.symm y) (σ.symm x) (by have := hy.1.2; omega)
          simp only [Equiv.apply_symm_apply] at this
          exact max_le_max this le_rfl
        · intro y _; exact hpos y
    _ = ∑ m ∈ T, max (g m) 0 := by
        rw [Finset.inter_comm, Finset.sum_inter_add_sum_sdiff]


noncomputable def Phi (X : Market) (d : Tables X) (q : Policy X) (γ : ℝ) : ℝ :=
  primarySupport X d q + γ * addonSupport X d q

lemma phi_eq (X : Market) (d : Tables X) (q : Policy X) (γ : ℝ) :
    Phi X d q γ = ∑ m, (if q.selected m then discountScore X d γ m (q.original m) (q.discount m)
      else ordinaryScore X d γ m (q.original m)) := by
  unfold Phi primarySupport addonSupport
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp [discountScore, ordinaryScore] <;> ring

lemma phi_le (X : Market) (d : Tables X) (q : Policy X) (γ : ℝ) (w : SupportWitness X)
    (hq : Feasible X q) (hw : IsSupportWitness X d γ w) : Phi X d q γ ≤ gridSupport X d γ w := by
  classical
  rw [phi_eq]
  have h1 : ∀ m, (if q.selected m then discountScore X d γ m (q.original m) (q.discount m)
      else ordinaryScore X d γ m (q.original m)) ≤
      ordinaryScore X d γ m (w.ordinary m) + (if q.selected m then gain X d γ w m else 0) := by
    intro m
    split_ifs
    · have := hw.2.2.1 m (q.original m) (q.discount m) (hq.2 m)
      simp only [gain]; linarith
    · have := hw.1 m (q.original m); linarith
  refine (Finset.sum_le_sum (fun m _ => h1 m)).trans ?_
  unfold gridSupport
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  apply add_le_add_right
  rw [← Finset.sum_filter]
  have hc : (Finset.univ.filter (fun m => q.selected m = true)).card ≤ X.S := by
    have := hq.1
    unfold selectedCount at this
    rw [Finset.card_filter]; exact this
  refine (greedy (gain X d γ w) w.rank hw.2.2.2 _ hc).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro m _
  simp [chosen]


section DP
variable (X : Market) (d : Tables X) (K : ℕ) (w : OfflineChoices X K)

lemma dp_ge (q : Policy X) : ∀ (l : List (Fin X.N)) (j : ℕ),
    (l.map (fun n => d (.core n (q.core n)) * X.core (q.core n))).sum +
      gridSupport X d (((j + (l.map (fun n => (w.rounded n (q.core n)).val)).sum : ℕ) : ℝ) / K)
        (w.support (j + (l.map (fun n => (w.rounded n (q.core n)).val)).sum)) ≤ dp X d K w l j := by
  intro l
  induction l with
  | nil => intro j; simp [dp]
  | cons n ns ih =>
    intro j
    simp only [dp, List.map_cons, List.sum_cons]
    have h1 := ih (j + (w.rounded n (q.core n)).val)
    have h2 : d (.core n (q.core n)) * X.core (q.core n) + dp X d K w ns (j + (w.rounded n (q.core n)).val)
        ≤ sSup (Set.range (fun p : Fin X.nc =>
          d (.core n p) * X.core p + dp X d K w ns (j + (w.rounded n p).val))) :=
      le_csSup (Set.finite_range _).bddAbove ⟨q.core n, rfl⟩
    rw [← add_assoc j] 
    linarith

lemma gb_succ (p : Policy X) (i : ℕ) (hi : i < X.N) :
    gridBefore X K w p (i + 1) = gridBefore X K w p i + (w.rounded ⟨i, hi⟩ (p.core ⟨i, hi⟩)).val := by
  unfold gridBefore
  have key : ∀ n : Fin X.N, (if n.val < i + 1 then (w.rounded n (p.core n)).val else 0) =
      (if n.val < i then (w.rounded n (p.core n)).val else 0) +
      (if n = ⟨i, hi⟩ then (w.rounded n (p.core n)).val else 0) := by
    intro n
    by_cases h1 : n.val < i
    · have : n ≠ ⟨i, hi⟩ := fun h => by rw [h] at h1; simp at h1
      simp [h1, this, show n.val < i + 1 by omega]
    · by_cases h2 : n.val = i
      · have : n = ⟨i, hi⟩ := Fin.ext h2
        subst this; simp
      · have : n ≠ ⟨i, hi⟩ := fun h => h2 (by rw [h])
        simp [h1, this, show ¬ n.val < i + 1 by omega]
  rw [Finset.sum_congr rfl (fun n _ => key n), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma path (p : Policy X)
    (hp : ∀ n : Fin X.N,
      dp X d K w ((List.finRange X.N).drop n.val) (gridBefore X K w p n.val) =
        d (.core n (p.core n)) * X.core (p.core n) +
          dp X d K w ((List.finRange X.N).drop (n.val + 1))
            (gridBefore X K w p n.val + (w.rounded n (p.core n)).val)) :
    ∀ k ≤ X.N, dp X d K w ((List.finRange X.N).drop (X.N - k)) (gridBefore X K w p (X.N - k)) =
      (∑ n : Fin X.N, if X.N - k ≤ n.val then d (.core n (p.core n)) * X.core (p.core n) else 0) +
        gridSupport X d ((gridBefore X K w p X.N : ℝ) / K) (w.support (gridBefore X K w p X.N)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    rw [List.drop_eq_nil_of_le (by simp)]
    have : ∀ n : Fin X.N, ¬ X.N ≤ n.val := fun n => by have := n.isLt; omega
    simp [dp, this]
  | succ k ih =>
    intro hk
    have hi : X.N - (k + 1) < X.N := by omega
    have e : X.N - (k + 1) + 1 = X.N - k := by omega
    have := hp ⟨X.N - (k + 1), hi⟩
    simp only at this
    rw [this, e, ← gb_succ X K w p _ hi, e, ih (by omega)]
    rw [← add_assoc]
    congr 1
    have key : ∀ n : Fin X.N, (if X.N - (k + 1) ≤ n.val then d (.core n (p.core n)) * X.core (p.core n) else 0)
        = (if n = ⟨X.N - (k + 1), hi⟩ then d (.core n (p.core n)) * X.core (p.core n) else 0) +
          (if X.N - k ≤ n.val then d (.core n (p.core n)) * X.core (p.core n) else 0) := by
      intro n
      by_cases h2 : n.val = X.N - (k + 1)
      · have : n = ⟨X.N - (k + 1), hi⟩ := Fin.ext h2
        subst this; simp; intro h; omega
      · have : n ≠ ⟨X.N - (k + 1), hi⟩ := fun h => h2 (by rw [h])
        by_cases h3 : X.N - k ≤ n.val
        · simp [this, h3, show X.N - (k + 1) ≤ n.val by omega]
        · simp [this, h3, show ¬ X.N - (k + 1) ≤ n.val by omega]
    rw [Finset.sum_congr rfl (fun n _ => key n), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

end DP


lemma orig_le (X : Market) (s : Fin X.ns) : X.original s ≤ priceScale X :=
  le_max_of_le_right (le_csSup (Set.finite_range _).bddAbove ⟨s, rfl⟩)

lemma addon_bounds (X : Market) (d : Tables X) (hd : IsDemand X d) (q : Policy X)
    (hq : ∀ m, q.selected m = true → X.discount (q.discount m) < X.original (q.original m)) :
    0 ≤ addonSupport X d q ∧ addonSupport X d q ≤ X.M * priceScale X := by
  have hterm : ∀ m, 0 ≤ (if q.selected m then
      d (.discounted m (q.discount m)) * X.discount (q.discount m)
      else d (.ordinary m (q.original m)) * X.original (q.original m)) ∧
      (if q.selected m then
      d (.discounted m (q.discount m)) * X.discount (q.discount m)
      else d (.ordinary m (q.original m)) * X.original (q.original m)) ≤ priceScale X := by
    intro m
    have hP := orig_le X (q.original m)
    split_ifs with hs
    · have h1 := hd (.discounted m (q.discount m))
      have h2 := X.discount_nonneg (q.discount m)
      have h3 := hq m hs
      refine ⟨mul_nonneg h1.1 h2, ?_⟩
      nlinarith [h1.2]
    · have h1 := hd (.ordinary m (q.original m))
      have h2 := X.original_nonneg (q.original m)
      refine ⟨mul_nonneg h1.1 h2, ?_⟩
      nlinarith [h1.2]
  refine ⟨Finset.sum_nonneg (fun m _ => (hterm m).1), ?_⟩
  unfold addonSupport
  calc _ ≤ ∑ _m : Fin X.M, priceScale X := Finset.sum_le_sum (fun m _ => (hterm m).2)
    _ = X.M * priceScale X := by simp

lemma phi_lip (X : Market) (d : Tables X) (hd : IsDemand X d) (q : Policy X)
    (hq : ∀ m, q.selected m = true → X.discount (q.discount m) < X.original (q.original m))
    (x y : ℝ) : Phi X d q x ≤ Phi X d q y + X.M * priceScale X * |x - y| := by
  obtain ⟨h1, h2⟩ := addon_bounds X d hd q hq
  unfold Phi
  have : (x - y) * addonSupport X d q ≤ |x - y| * (X.M * priceScale X) := by
    calc (x - y) * addonSupport X d q ≤ |x - y| * addonSupport X d q :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h1
      _ ≤ |x - y| * (X.M * priceScale X) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  nlinarith

lemma round_err (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (K : ℕ) (hK : 1 ≤ K) (r : Fin (K + 1))
    (hr : ∀ q : Fin (K + 1), |x - (r : ℕ) / (K : ℝ)| ≤ |x - (q : ℕ) / (K : ℝ)|) :
    |x - (r : ℕ) / (K : ℝ)| ≤ 1 / (2 * K) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set q0 := ⌊x * K + 1 / 2⌋₊ with hq0
  have hnn : 0 ≤ x * K + 1 / 2 := by nlinarith [hx.1]
  have f1 := Nat.floor_le hnn
  have f2 := Nat.lt_floor_add_one (x * K + 1 / 2)
  have hq0K : q0 < K + 1 := by
    have : (q0 : ℝ) < K + 1 := by nlinarith [hx.2]
    exact_mod_cast this
  refine (hr ⟨q0, hq0K⟩).trans ?_
  simp only
  rw [show x - (q0 : ℝ) / K = (x * K - q0) / K by field_simp, abs_div, abs_of_pos (by linarith : (0:ℝ) < K)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  rw [← hq0] at f1 f2
  have : |x * K - q0| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith


lemma gb_N (X : Market) (K : ℕ) (w : OfflineChoices X K) (q : Policy X) :
    gridBefore X K w q X.N = ∑ n : Fin X.N, (w.rounded n (q.core n)).val := by
  unfold gridBefore
  apply Finset.sum_congr rfl
  intro n _; simp [n.isLt]

lemma gb_le (X : Market) (K : ℕ) (w : OfflineChoices X K) (q : Policy X) :
    gridBefore X K w q X.N ≤ X.N * K := by
  rw [gb_N]
  calc _ ≤ ∑ _n : Fin X.N, K := Finset.sum_le_sum (fun n _ => Nat.lt_succ_iff.1 (w.rounded n (q.core n)).isLt)
    _ = X.N * K := by simp

lemma demand_err (X : Market) (d : Tables X) (hd : IsDemand X d) (K : ℕ) (hK : 1 ≤ K)
    (w : OfflineChoices X K) (hw : IsOfflineChoices X d K w) (q : Policy X) :
    |coreDemand X d q - (gridBefore X K w q X.N : ℝ) / K| ≤ X.N * (1 / (2 * K)) := by
  rw [gb_N]
  push_cast
  rw [Finset.sum_div]
  unfold coreDemand
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _n : Fin X.N, (1 / (2 * (K : ℝ))) :=
        Finset.sum_le_sum (fun n _ => round_err _ (hd _) K hK _ (hw.1 n (q.core n)))
    _ = _ := by simp

lemma rev_split (X : Market) (d : Tables X) (q : Policy X) :
    revenue X d q = (∑ n, d (.core n (q.core n)) * X.core (q.core n)) + Phi X d q (coreDemand X d q) := by
  unfold revenue Phi; ring

lemma dp_full (X : Market) (d : Tables X) (K : ℕ) (w : OfflineChoices X K) (q : Policy X) :
    (∑ n, d (.core n (q.core n)) * X.core (q.core n)) +
      gridSupport X d ((gridBefore X K w q X.N : ℝ) / K) (w.support (gridBefore X K w q X.N))
      ≤ dp X d K w (List.finRange X.N) 0 := by
  have := dp_ge X d K w q (List.finRange X.N) 0
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def, zero_add, ← gb_N] at this
  exact this

theorem main (X : Market) (d : Tables X) (hd : IsDemand X d)
    (hX : Operational X) (K : ℕ) (hK : 1 ≤ K) (p : Policy X)
    (hp : IsOfflineOutput X d K p) :
    optimum X d - revenue X d p ≤ priceScale X * X.M * X.N / K := by
  obtain ⟨w, hw, hdp, hout⟩ := hp
  set j := gridBefore X K w p X.N with hj
  set z := w.support j with hz
  have hzw : IsSupportWitness X d ((j : ℝ) / K) z := hw.2 j (gb_le X K w p)
  simp only at hout
  have hselp : ∀ m, p.selected m = true → X.discount (p.discount m) < X.original (p.original m) := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := hout m
    rw [h3 hm, h2, ← h1, if_pos hm]
    exact hzw.2.1 m
  have hphip : Phi X d p ((j : ℝ) / K) = gridSupport X d ((j : ℝ) / K) z := by
    rw [phi_eq]; unfold gridSupport
    apply Finset.sum_congr rfl
    intro m _
    obtain ⟨h1, h2, h3⟩ := hout m
    by_cases hc : chosen X d ((j : ℝ) / K) z m = true
    · have hs : p.selected m = true := by rw [h1]; exact hc
      rw [if_pos hs, if_pos hc, h3 hs, h2, if_pos hc]
      simp only [gain]; ring
    · have hs : ¬ p.selected m = true := by rw [h1]; exact hc
      rw [if_neg hs, if_neg hc, h2, if_neg hc, add_zero]
  have hpath := path X d K w p hdp X.N le_rfl
  simp only [Nat.sub_self, List.drop_zero, zero_le, if_true] at hpath
  have hgb0 : gridBefore X K w p 0 = 0 := by simp [gridBefore]
  rw [hgb0, ← hj, ← hz] at hpath
  set δ := (X.M : ℝ) * priceScale X * (X.N * (1 / (2 * K))) with hδ
  have hPM : 0 ≤ (X.M : ℝ) * priceScale X := by
    exact mul_nonneg (Nat.cast_nonneg _)
      ((X.original_nonneg ⟨0, X.hs⟩).trans (orig_le X ⟨0, X.hs⟩))
  have hkey : ∀ q, Feasible X q → revenue X d q ≤ revenue X d p + 2 * δ := by
    intro q hq
    set jq := gridBefore X K w q X.N
    have e1 := phi_lip X d hd q (fun m _ => hq.2 m) (coreDemand X d q) ((jq : ℝ) / K)
    have e1' := demand_err X d hd K hK w hw q
    have e2 := phi_le X d q _ _ hq (hw.2 jq (gb_le X K w q))
    have e3 := dp_full X d K w q
    have e4 := phi_lip X d hd p hselp ((j : ℝ) / K) (coreDemand X d p)
    have e5 := demand_err X d hd K hK w hw p
    rw [← hj, abs_sub_comm] at e5
    rw [rev_split, rev_split]
    have m1 : (X.M : ℝ) * priceScale X * |coreDemand X d q - (jq : ℝ) / K| ≤ δ :=
      mul_le_mul_of_nonneg_left e1' hPM
    have m2 : (X.M : ℝ) * priceScale X * |(j : ℝ) / K - coreDemand X d p| ≤ δ :=
      mul_le_mul_of_nonneg_left e5 hPM
    linarith
  have hne : {v | ∃ q : Policy X, Feasible X q ∧ v = revenue X d q}.Nonempty := by
    obtain ⟨q, hq⟩ := hX; exact ⟨_, q, hq, rfl⟩
  have hopt : optimum X d ≤ revenue X d p + 2 * δ := by
    apply csSup_le hne
    rintro v ⟨q, hq, rfl⟩
    exact hkey q hq
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have : 2 * δ = priceScale X * X.M * X.N / K := by
    rw [hδ]; field_simp
  linarith

end L3

theorem solution (X : Market) (d : Tables X) (hd : IsDemand X d)
    (hX : Operational X) (K : ℕ) (hK : 1 ≤ K) (p : Policy X)
    (hp : IsOfflineOutput X d K p) :
    optimum X d - revenue X d p ≤ priceScale X * X.M * X.N / K :=
  L3.main X d hd hX K hK p hp
