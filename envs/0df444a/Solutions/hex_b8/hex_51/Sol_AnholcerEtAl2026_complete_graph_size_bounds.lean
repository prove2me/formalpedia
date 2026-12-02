-- Prove2me | solution 1 for AnholcerEtAl2026.complete_graph_size_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:51:35.129154+00:00
-- url     : https://prove2.me/submissions/cd50c0bc-4e22-4f3b-a66d-599301433687

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Theorems.hex_c6.hex_c4.Thm_AnholcerEtAl2026_count_spread
import Theorems.hex_fc.hex_a3.Thm_AnholcerEtAl2026_terminal_deficit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace AnholcerEtAl2026

open Finset

variable {n m : ℕ}

private lemma best_mem_of_nonempty (σ : Fin n → Equiv.Perm (Fin m)) (a : Fin n)
    {S : Finset (Fin m)} (hS : S.Nonempty) (fallback : Fin m) : best σ a S fallback ∈ S := by
  rw [best, dif_pos hS]
  obtain ⟨g, hg, he⟩ := mem_map.mp (max'_mem (S.map (σ a).toEmbedding) (by simpa using hS))
  rw [← he]
  simpa using hg

private lemma rank_le_rank_best (σ : Fin n → Equiv.Perm (Fin m)) (a : Fin n)
    {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S) (fallback : Fin m) :
    σ a g ≤ σ a (best σ a S fallback) := by
  rw [best, dif_pos ⟨g, hg⟩, Equiv.apply_symm_apply]
  exact le_max' (S.map (σ a).toEmbedding) (σ a g) (mem_map.mpr ⟨g, hg, rfl⟩)

/-- A prescribed permutation of the goods is the greedy run if every picker ranks her assigned
    good above all goods assigned to later turns. -/
private lemma taken_eq_of_rank_decreasing (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n)
    (q : Equiv.Perm (Fin m))
    (hr : ∀ s t, s < t → σ (w s) (q t) < σ (w s) (q s)) :
    taken σ w = q := by
  have hbest (s : Fin m) (H : ∀ t : Fin m, q t ∈ rem σ w s ↔ s ≤ t) :
      taken σ w s = q s := by
    have hs : q s ∈ rem σ w s := (H s).2 le_rfl
    let u := q.symm (taken σ w s)
    have hu_eq : q u = taken σ w s := q.apply_symm_apply _
    have hu : s ≤ u := (H u).1 (hu_eq ▸ best_mem_of_nonempty σ (w s) ⟨q s, hs⟩ s)
    have hle := rank_le_rank_best σ (w s) hs s
    change σ (w s) (q s) ≤ σ (w s) (taken σ w s) at hle
    rw [← hu_eq] at hle
    have hus : u = s := le_antisymm (le_of_not_gt fun hlt => (not_lt_of_ge hle) (hr s u hlt)) hu
    rw [← hu_eq, hus]
  have hstep (k : ℕ) : ∀ t : Fin m, q t ∈ rem σ w k ↔ k ≤ (t : ℕ) := by
    induction k with
    | zero => simp [rem]
    | succ k ih =>
      intro t
      by_cases hk : k < m
      · let s : Fin m := ⟨k, hk⟩
        have hb : best σ (w s) (rem σ w k) s = q s := hbest s ih
        have hne : (¬ q t = q s) ↔ (t : ℕ) ≠ k := by
          change q t ≠ q s ↔ (t : ℕ) ≠ k
          rw [q.injective.ne_iff, ← Fin.val_ne_iff]
        rw [rem, dif_pos hk, show (⟨k, hk⟩ : Fin m) = s from rfl, hb,
          mem_sdiff, mem_singleton, ih, hne]
        omega
      · rw [rem, dif_neg hk, ih]
        omega
  funext s
  exact hbest s (hstep s)

/-- Any observer ranking consistent with the observer's own greedy picks is realizable with the
    goods labelled by their turn of selection. -/
private lemma exists_profile_taken_id (w : Fin m → Fin n) (i : Fin n) (r : Equiv.Perm (Fin m))
    (hr : ∀ s t, w s = i → s < t → r t < r s) :
    ∃ σ : Fin n → Equiv.Perm (Fin m), σ i = r ∧ taken σ w = id := by
  let σ : Fin n → Equiv.Perm (Fin m) := fun a => if a = i then r else Fin.revPerm
  refine ⟨σ, if_pos rfl, taken_eq_of_rank_decreasing σ w (Equiv.refl _) ?_⟩
  intro s t hst
  by_cases hs : w s = i
  · simpa [σ, hs] using hr s t hs hst
  · simpa [σ, hs, Fin.revPerm] using Fin.rev_lt_rev.mpr hst

/-- An injective linearly ordered key induces a permutation that assigns higher scores to
    earlier keys. -/
private lemma exists_ranking_of_key {α : Type*} [LinearOrder α] (key : Fin m → α)
    (hk : Function.Injective key) :
    ∃ r : Equiv.Perm (Fin m), ∀ s t, r t < r s ↔ key s < key t := by
  let lower (s : Fin m) := univ.filter fun t => key s < key t
  let rank (s : Fin m) : Fin m := ⟨(lower s).card, by
    simpa using card_lt_univ_of_notMem (x := s) (s := lower s) (by simp [lower])⟩
  have hrank {s t : Fin m} (hst : key s < key t) : rank t < rank s := by
    change (lower t).card < (lower s).card
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨?_, fun he => ?_⟩
    · intro u hu
      simp only [lower, mem_filter, mem_univ, true_and] at hu ⊢
      exact hst.trans hu
    · have ht : t ∈ lower s := by simp [lower, hst]
      rw [← he] at ht
      simp [lower] at ht
  have hinj : Function.Injective rank := by
    intro s t hst
    apply hk
    rcases lt_trichotomy (key s) (key t) with h | h | h
    · exact ((hrank h).ne hst.symm).elim
    · exact h
    · exact ((hrank h).ne hst).elim
  refine ⟨Equiv.ofBijective rank hinj.bijective_of_finite, fun s t => ⟨fun h => ?_, hrank⟩⟩
  change rank t < rank s at h
  rcases lt_trichotomy (key s) (key t) with hst | hst | hst
  · exact hst
  · exact (h.ne (congrArg rank (hk hst)).symm).elim
  · exact (h.asymm (hrank hst)).elim

private lemma sum_self_rank_filter (r : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    (∑ g ∈ S, ((S.filter fun t => r g < r t).card : ℤ)) = (S.card.choose 2 : ℤ) := by
  let T := S.map r.toEmbedding
  have hpair : ((S ×ˢ S).filter (fun p => r p.1 < r p.2)).card = S.card.choose 2 := by
    calc
      _ = ((T ×ˢ T).filter (fun p => p.1 < p.2)).card := by
        apply card_equiv (Equiv.prodCongr r r)
        intro p
        rcases p with ⟨s, t⟩
        simp [T]
      _ = _ := by rw [card_product_filter_lt, card_map]
  rw [← hpair, ← sum_boole (R := ℤ), sum_product]
  exact sum_congr rfl fun g _ => (sum_boole (fun t => r g < r t) S).symm

private lemma card_turnsOf_eq_count (w : List (Fin n)) (a : Fin n) :
    (turnsOf w a).card = w.count a := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => w.get t = a)
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  rw [turnsOf, h]
  calc
    _ = ((List.finRange w.length).map w.get).count a := by
      rw [List.count_eq_countP, List.countP_map]
      simp only [Function.comp_def, Bool.beq_eq_decide_eq]
    _ = _ := congrArg (List.count a) hm

private lemma sum_counts_eq_length (w : List (Fin n)) : (∑ a, w.count a) = w.length := by
  simp_rw [← card_turnsOf_eq_count, turnsOf]
  simpa using sum_card_fiberwise_eq_card_filter univ univ w.get

private lemma val_add_card_higher (r : Equiv.Perm (Fin m)) (t : Fin m) :
    (r t : ℕ) + 1 + (univ.filter fun u => r t < r u).card = m := by
  have hcard : (univ.filter fun u => r t < r u).card = (Ioi (r t)).card :=
    card_equiv r (by simp)
  rw [hcard, Fin.card_Ioi]
  have ht := (r t).isLt
  omega

private lemma two_mul_choose_two (k : ℕ) : 2 * (k.choose 2 : ℤ) = k * ((k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have h : 2 * (Nat.choose (k + 1) 2 : ℤ) = ((k : ℤ) + 1) * k := by
      exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq k 1).symm :
        2 * Nat.choose (k + 1) 2 = (k + 1) * k)
    simpa using h

/-- If `j` has more than `p + d` turns, universality bounds `2 * d * w.length`,
where `p` is the number of turns of `i`. -/
theorem count_gap (w : List (Fin n)) (hw : Universal ⊤ w) (i j : Fin n) (d : ℕ)
    (hgap : (turnsOf w i).card + d < (turnsOf w j).card) :
    let p := (turnsOf w i).card
    2 * d * w.length ≤ 2 * p ^ 2 + 4 * p * d + d * (d - 1) := by
  classical
  let P := turnsOf w i
  let Q := turnsOf w j
  let p := P.card
  let τ := p + d
  change τ < Q.card at hgap
  change 2 * d * w.length ≤ 2 * p ^ 2 + 4 * p * d + d * (d - 1)
  have hij : i ≠ j := by
    rintro rfl
    change Q.card + d < Q.card at hgap
    omega
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hgap.le
  obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (Q \ T).card by
    rw [card_sdiff_of_subset hT, hTc]
    omega)
  let A := P ∪ T
  let key (t : Fin w.length) : ℕ ×ₗ Fin w.length := toLex (if t ∈ A then 0 else 1, t)
  obtain ⟨r, hr⟩ := exists_ranking_of_key key
    (fun _ _ h => congrArg (fun k => (ofLex k).2) h)
  have hfirst (s t : Fin w.length) (hs : s ∈ A) (ht : t ∉ A) : r t < r s := by
    rw [hr, Prod.Lex.lt_iff]
    simp [key, hs, ht]
  obtain ⟨σ, hσ, hrun⟩ := exists_profile_taken_id (turnFn w) i r (by
    intro s t hs hst
    have hsA : s ∈ A := mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hs⟩)
    by_cases ht : t ∈ A
    · rw [hr, Prod.Lex.lt_iff]
      simp [key, hsA, ht, hst]
    · exact hfirst s t hsA ht)
  have hbundle (a : Fin n) : bundle σ (turnFn w) a = turnsOf w a := by
    change (turnsOf w a).image (taken σ (turnFn w)) = turnsOf w a
    rw [hrun, image_id]
  have hfair := hw σ i j ((SimpleGraph.top_adj i j).2 hij)
  unfold EFXArc at hfair
  rw [hbundle i, hbundle j] at hfair
  have hworth : worth σ i T ≤ worth σ i P := by
    apply le_trans _ (hfair g (mem_sdiff.mp hg).1)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro t ht
    exact mem_sdiff.mpr ⟨hT ht, by
      rintro htg
      exact (mem_sdiff.mp hg).2 ((mem_singleton.mp htg) ▸ ht)⟩
  have hval (t : Fin w.length) :
      (val σ i t : ℤ) + ((univ.filter fun u => r t < r u).card : ℤ) = w.length := by
    rw [val, hσ]
    exact_mod_cast val_add_card_higher r t
  have hown (s : Fin w.length) :
      (val σ i s : ℤ) ≤ w.length - ((P.filter fun u => r s < r u).card : ℤ) := by
    have hc : (P.filter fun u => r s < r u).card ≤ (univ.filter fun u => r s < r u).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have hc' := (show ((P.filter fun u => r s < r u).card : ℤ) ≤
      (univ.filter fun u => r s < r u).card by exact_mod_cast hc)
    linarith [hval s]
  have htarget (t : Fin w.length) (ht : t ∈ T) :
      (w.length : ℤ) - p - ((T.filter fun u => r t < r u).card : ℤ) ≤ val σ i t := by
    have hc : (univ.filter fun u => r t < r u).card ≤
        p + (T.filter fun u => r t < r u).card := by
      refine (card_le_card ?_).trans (card_union_le P (T.filter fun u => r t < r u))
      intro u hu
      have hru := (mem_filter.mp hu).2
      have huA : u ∈ A := by
        by_contra hnot
        exact hru.asymm (hfirst t u (mem_union_right _ ht) hnot)
      exact (mem_union.mp huA).elim (mem_union_left _) (fun huT =>
        mem_union_right _ (mem_filter.mpr ⟨huT, hru⟩))
    have hc' : ((univ.filter fun u => r t < r u).card : ℤ) ≤
        p + ((T.filter fun u => r t < r u).card : ℤ) := by exact_mod_cast hc
    linarith [hval t]
  have hownSum : (worth σ i P : ℤ) ≤ (p : ℤ) * w.length - (p.choose 2 : ℤ) := by
    unfold worth
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ s ∈ P, ((w.length : ℤ) - ((P.filter fun u => r s < r u).card : ℤ)) :=
        sum_le_sum (fun s _ => hown s)
      _ = _ := by rw [sum_sub_distrib, sum_self_rank_filter]; simp [p, mul_comm]
  have htargetSum : (τ : ℤ) * ((w.length : ℤ) - p) - (τ.choose 2 : ℤ) ≤ worth σ i T := by
    unfold worth
    rw [Nat.cast_sum]
    calc
      _ = ∑ t ∈ T, ((w.length : ℤ) - p - ((T.filter fun u => r t < r u).card : ℤ)) := by
        simp only [sum_sub_distrib, sum_self_rank_filter, sum_const, nsmul_eq_mul, hTc, mul_sub]
      _ ≤ _ := sum_le_sum htarget
  have hsum := htargetSum.trans ((Int.ofNat_le.mpr hworth).trans hownSum)
  have hbound : 2 * (d : ℤ) * w.length ≤
      2 * (p : ℤ) ^ 2 + 4 * p * d + d * ((d : ℤ) - 1) := by
    have hτ : (τ : ℤ) = (p : ℤ) + d := by simp [τ]
    have hchoose := two_mul_choose_two τ
    rw [hτ] at hsum hchoose
    nlinarith only [hsum, two_mul_choose_two p, hchoose]
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.succ_sub_one]
    norm_num only [Nat.cast_succ, add_sub_cancel_right] at hbound
    exact_mod_cast hbound

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

private theorem graph_card_turns {n : ℕ} (w : List (Fin n)) (a : Fin n) :
    (turnsOf w a).card = w.count a := by
  unfold turnsOf
  rw [List.count_eq_countP]
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => w.get t = a)
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  calc
    _ = (List.finRange w.length).countP (fun t => decide (w.get t = a)) := h
    _ = ((List.finRange w.length).map w.get).countP (· == a) := by
      rw [List.countP_map]
      apply List.countP_congr
      simp
    _ = _ := by rw [hm]

private theorem graph_sum_counts {n : ℕ} (w : List (Fin n)) : (∑ a, w.count a) = w.length := by
  simp only [← graph_card_turns, turnsOf]
  simpa only [mem_univ, filter_true, card_univ, Fintype.card_fin] using
    sum_card_fiberwise_eq_card_filter (univ : Finset (Fin w.length)) (univ : Finset (Fin n)) w.get

private theorem graph_lift_nonneg {n : ℕ} (w : List (Fin n)) (a b : Fin n) (g : Fin w.length) :
    0 ≤ liftGain w 1 a b g := by
  rw [liftGain, sub_nonneg]
  exact le_sup' (f := walk w 1 a b) (mem_Icc.mpr ⟨le_rfl, g.isLt⟩)

private theorem graph_nonempty {n : ℕ} (w : List (Fin n)) (hw : Universal ⊤ w) (hm : n < w.length)
    (he : ∀ {k : ℕ} (G : SimpleGraph (Fin k)) (u : List (Fin k)),
      Universal G u ↔ ∀ i j, G.Adj i j → ∀ hx : (turnsOf u j).Nonempty,
        (F u j : ℤ) - F u i + Lam u 1 i j ≤ cval u ((turnsOf u j).max' hx)) :
    ∀ a, 0 < w.count a := by
  have hex : ∃ b, 1 < w.count b := by
    by_contra! h
    have hs : w.length ≤ n := calc
      _ = ∑ x, w.count x := (graph_sum_counts w).symm
      _ ≤ ∑ _ : Fin n, 1 := sum_le_sum (fun x _ => h x)
      _ = n := by simp
    omega
  obtain ⟨b,hb⟩ := hex
  intro a
  by_contra! ha
  have hne : a ≠ b := by intro h; subst b; omega
  have ha' : turnsOf w a = ∅ := card_eq_zero.mp (by rw [graph_card_turns]; omega)
  have hb' : 1 < (turnsOf w b).card := by rwa [graph_card_turns]
  have hbn : (turnsOf w b).Nonempty := card_pos.mp (by omega)
  let t := (turnsOf w b).max' hbn
  have ht : t ∈ turnsOf w b := max'_mem _ _
  have hpos : 0 < ((turnsOf w b).erase t).card := by rw [card_erase_of_mem ht]; omega
  obtain ⟨u,hu⟩ := card_pos.mp hpos
  have hsum := sum_erase_add (turnsOf w b) (cval w) ht
  have hu' := single_le_sum (f := cval w) (fun _ _ => Nat.zero_le _) hu
  have hp : 0 < cval w u := Nat.sub_pos_of_lt u.isLt
  have hlt : cval w t < F w b := by unfold F; omega
  have hF : F w a = 0 := by simp [F,ha']
  have hLam : 0 ≤ Lam w 1 a b := sum_nonneg (fun g _ => graph_lift_nonneg w a b g)
  have hineq := (he ⊤ w).mp hw a b (by simpa using hne) hbn
  change (F w b : ℤ) - F w a + Lam w 1 a b ≤ cval w t at hineq
  omega

private theorem deficit_bounds {n p B C m : ℕ} (hn : 3 ≤ n)
    (hp : 0 < p) (horder : p ≤ C ∧ C ≤ B)
    (hs : B ≤ p + (p + n - 3) / (n - 2))
    (hout : m - B - C ≤ 2*n-1) (hmin : (n-2)*p ≤ m-B-C)
    (hgap : ∀ d : ℕ, p+d+1 ≤ B → 2*d*m ≤ 2*p*p + 4*p*d + d*(d-1)) :
    (6 ≤ n → B ≤ 3) ∧ (n = 5 → m ≤ 17) ∧ (n = 4 → m ≤ 15) ∧ (n = 3 → m ≤ 21) := by
  have hsum : m ≤ 2*n-1+B+C := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro hg
    have hpl : p ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left (n-2) (show 3 ≤ p by omega)
      omega
    have hdiv : (p+n-3)/(n-2) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  · rintro rfl
    have hpl : p ≤ 3 := by omega
    have hdiv : (p+5-3)/(5-2) < 2 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    omega
  · rintro rfl
    have hpl : p ≤ 3 := by omega
    by_cases hb : B ≤ 4
    · omega
    have hps : p = 3 := by omega
    have hg := hgap 1 (by omega)
    rw [hps] at hg
    omega
  · rintro rfl
    have hpl : p ≤ 5 := by omega
    by_cases h : p ≤ 4
    · omega
    by_contra! h
    have hb : 9 ≤ B := by omega
    have hh := hgap 3 (by omega)
    have hp5 : p = 5 := by omega
    rw [hp5] at hh
    omega

private theorem graph_size_of_counts {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n))
    (hne : ∀ a, 0 < w.count a)
    (hspread : ∀ a b : Fin n, (∀ x, w.count a ≤ w.count x) →
      w.count b ≤ w.count a + (w.count a+n-3)/(n-2))
    (hterminal : ∀ y z : Fin n, y ≠ z → (∀ x, w.count x ≤ w.count y) →
      (∀ x, x ≠ y → w.count x ≤ w.count z) → w.length-w.count y-w.count z ≤ 2*n-1)
    (hgap : ∀ a b : Fin n, a ≠ b → ∀ d : ℕ, w.count a+d+1 ≤ w.count b →
      2*d*w.length ≤ 2*w.count a*w.count a + 4*w.count a*d + d*(d-1)) :
    (6 ≤ n → (∀ a, w.count a ≤ 3) ∧ w.length ≤ 3 * n) ∧
    (n = 5 → w.length ≤ 17) ∧ (n = 4 → w.length ≤ 15) ∧ (n = 3 → w.length ≤ 21) := by
  classical
  have H : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩, mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ w.count H
  obtain ⟨b,hb,hbest⟩ := exists_max_image univ w.count H
  have H' : ((univ : Finset (Fin n)).erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hb, card_univ, Fintype.card_fin]
    omega
  obtain ⟨c,hc,hsecond⟩ := exists_max_image (univ.erase b) w.count H'
  have hcb := (mem_erase.mp hc).1
  have hbc : w.count c ≤ w.count b := hbest c (mem_univ _)
  have ham (x : Fin n) : w.count a ≤ w.count x := ha x (mem_univ _)
  have hbm (x : Fin n) : w.count x ≤ w.count b := hbest x (mem_univ _)
  have hcm (x : Fin n) (hx : x ≠ b) : w.count x ≤ w.count c := hsecond x (mem_erase.mpr ⟨hx,mem_univ _⟩)
  have ht := hterminal b c hcb.symm hbm hcm
  let S := (univ.erase b).erase c
  have hS : S.card = n-2 := by
    rw [card_erase_of_mem hc, card_erase_of_mem hb, card_univ, Fintype.card_fin]
    omega
  have hs : ∑ x ∈ S, w.count x = w.length-w.count b-w.count c := by
    have h1 := sum_erase_add (univ.erase b) w.count hc
    have h2 := sum_erase_add univ w.count hb
    rw [graph_sum_counts] at h2
    change ∑ x ∈ S, w.count x + w.count c = _ at h1
    omega
  have hmin : (n-2)*w.count a ≤ w.length-w.count b-w.count c := by
    calc
      _ = ∑ _ ∈ S, w.count a := by rw [sum_const, hS, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ x ∈ S, w.count x := sum_le_sum (fun x _ => ham x)
      _ = _ := hs
  have hg (d : ℕ) (hd : w.count a+d+1 ≤ w.count b) :=
    hgap a b (by intro h; subst b; omega) d hd
  obtain ⟨h6,h5,h4,h3⟩ := deficit_bounds hn (hne a) ⟨ham c,hbc⟩
    (hspread a b ham) ht hmin hg
  refine ⟨fun h => ⟨fun x => (hbm x).trans (h6 h), ?_⟩,h5,h4,h3⟩
  rw [← graph_sum_counts]
  exact (sum_le_sum fun x _ => (hbm x).trans (h6 h)).trans (by simp [Nat.mul_comm])

end AnholcerEtAl2026

open AnholcerEtAl2026

theorem solution
    {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n)) (hw : Universal ⊤ w) (hm : n < w.length) :
    (6 ≤ n → (∀ a, w.count a ≤ 3) ∧ w.length ≤ 3 * n) ∧
    (n = 5 → w.length ≤ 17) ∧ (n = 4 → w.length ≤ 15) ∧ (n = 3 → w.length ≤ 21) := by
  have hp := graph_nonempty w hw hm universal_iff_exact
  apply graph_size_of_counts hn w hp (count_spread hn w hw hp) (terminal_deficit hn w hw hm)
  intro a b _ d h
  have h' : (turnsOf w a).card + d < (turnsOf w b).card := by
    rw [graph_card_turns,graph_card_turns]
    omega
  simpa only [graph_card_turns,pow_two, Nat.mul_assoc] using count_gap w hw a b d h'
