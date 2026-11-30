-- Prove2me | solution 1 for CS494S.Cmp.selBit_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:27:23.353051+00:00
-- url     : https://prove2.me/submissions/bed54420-54d3-4506-8d1b-3144118a4ed7

import Definitions.hex_a4.hex_29.Def_CS494S_Cmp
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
set_option autoImplicit false
namespace CS494S.Cmp
theorem cnt_eq_zero (n : ℕ) (f : ℕ → Bool) : cnt n f = 0 ↔ ∀ i < n, f i = false := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp
theorem bor_iff (n : ℕ) (f : ℕ → Bool) : bor n f = true ↔ ∃ i < n, f i = true := by
  unfold bor
  rw [decide_eq_true_iff, Nat.pos_iff_ne_zero, Ne, cnt_eq_zero]
  push Not
  simp
theorem snor_iff (n j : ℕ) (f : ℕ → Bool) :
    snor n j f = true ↔ ∀ i, j < i → i < n → f i = false := by
  unfold snor
  rw [decide_eq_true_iff, cnt_eq_zero]
  constructor
  · intro h i hj hi
    have := h i hi
    simpa [hj] using this
  · intro h i hi
    by_cases hj : j < i
    · simp [hj, h i hj hi]
    · simp [hj]
theorem bxs_false (n : ℕ) (f : ℕ → Bool) (h : ∀ i < n, f i = false) : bxs n f = false := by
  unfold bxs
  rw [(cnt_eq_zero n f).2 h]
  rfl
theorem bxs_single (n i0 : ℕ) (f : ℕ → Bool) (hi0 : i0 < n) (h : ∀ i < n, i ≠ i0 → f i = false) :
    bxs n f = f i0 := by
  unfold bxs cnt
  have hs : (Finset.range n).filter (fun i => f i = true) =
      if f i0 = true then {i0} else ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs with hf
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hfi⟩
        by_contra hne
        rw [h i hi hne] at hfi
        exact absurd hfi (by simp)
      · rintro rfl; exact ⟨hi0, hf⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hi hfi
      by_cases hne : i = i0
      · subst hne; exact hf hfi
      · rw [h i hi hne] at hfi; exact absurd hfi (by simp)
  rw [hs]
  cases hf : f i0 <;> simp
theorem bxs_sel (n i0 : ℕ) (u h : ℕ → Bool) (hi0 : i0 < n) (hu : ∀ i < n, u i = decide (i = i0)) :
    bxs n (fun i => u i && h i) = h i0 := by
  rw [bxs_single n i0 _ hi0]
  · simp [hu i0 hi0]
  · intro i hi hne
    simp [hu i hi, hne]
theorem lex_lt (F Q γ q s γ' q' s' : ℕ) (hq : q < Q) (hs : s < F)
    (h : γ < γ' ∨ (γ = γ' ∧ q < q') ∨ (γ = γ' ∧ q = q' ∧ s < s')) :
    (γ * Q + q) * F + s < (γ' * Q + q') * F + s' := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · have h1 : (γ * Q + q) * F + s < (γ * Q + q + 1) * F := by nlinarith
    have h2 : (γ * Q + q + 1) * F ≤ (γ' * Q + q') * F := by
      apply Nat.mul_le_mul_right
      nlinarith
    omega
  · have h1 : (γ * Q + q) * F + s < (γ * Q + q + 1) * F := by nlinarith
    have h2 : (γ * Q + q + 1) * F ≤ (γ * Q + q') * F := by
      apply Nat.mul_le_mul_right; omega
    omega
  · omega
theorem exists_top (N x y : ℕ) (hx : x < 2 ^ N) (hy : y < 2 ^ N) (hne : x ≠ y) :
    ∃ p, p < N ∧ (x.testBit p != y.testBit p) = true ∧
      ∀ j, p < j → (x.testBit j != y.testBit j) = false := by
  classical
  let P : ℕ → Prop := fun j => (x.testBit j != y.testBit j) = true
  have hex : ∃ j, P j := by
    by_contra hc
    push Not at hc
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    have := hc j
    simp only [P] at this
    cases hxj : x.testBit j <;> cases hyj : y.testBit j <;> simp_all
  have hbig : ∀ j, N ≤ j → ¬ P j := by
    intro j hj
    simp only [P, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hj))]
    simp
  obtain ⟨j0, hj0⟩ := hex
  have hj0N : j0 ≤ N := by
    by_contra h; exact hbig j0 (by omega) hj0
  refine ⟨Nat.findGreatest P N, ?_, Nat.findGreatest_spec hj0N hj0, ?_⟩
  · have hs := Nat.findGreatest_spec hj0N hj0
    have hle := Nat.findGreatest_le (P := P) N
    rcases Nat.lt_or_ge (Nat.findGreatest P N) N with h | h
    · exact h
    · exact absurd hs (hbig _ h)
  · intro j hj
    by_cases hjN : j ≤ N
    · have := Nat.findGreatest_is_greatest hj hjN
      simpa [P] using this
    · have := hbig j (by omega)
      simpa [P] using this
theorem dd_eq (F x y w s : ℕ) : dd F x y w s = (x.testBit (w * F + s) != y.testBit (w * F + s)) := rfl
theorem cmpOut_eq_same (F Q x : ℕ) : cmpOut F Q x x = false := by
  have hDS : ∀ q s, DS F Q x x q s = false := by
    intro q s; unfold DS; apply bxs_false; intro i _; simp [AD, dd]
  have hDB : ∀ s, DB F Q x x s = false := by
    intro s; unfold DB; apply bxs_false; intro i _; simp [BD, hDS]
  unfold cmpOut; apply bxs_false; intro i _; simp [E, T, hDB]
theorem cmpOut_eq_top (F Q x y γ0 q0 s0 : ℕ) (hq0 : q0 < Q) (hs0 : s0 < F) (hγ0 : γ0 < Q)
    (hp : (x.testBit ((γ0 * Q + q0) * F + s0) != y.testBit ((γ0 * Q + q0) * F + s0)) = true)
    (htop : ∀ j, (γ0 * Q + q0) * F + s0 < j → (x.testBit j != y.testBit j) = false) :
    cmpOut F Q x y = x.testBit ((γ0 * Q + q0) * F + s0) := by
  have hab : ∀ γ q s, q < Q → s < F →
      (γ0 < γ ∨ (γ0 = γ ∧ q0 < q) ∨ (γ0 = γ ∧ q0 = q ∧ s0 < s)) → dd F x y (γ * Q + q) s = false := by
    intro γ q s hq hs h
    rw [dd_eq]; exact htop _ (lex_lt F Q γ0 q0 s0 γ q s hq0 hs0 h)
  have hSG : ∀ γ, SG F Q x y γ = true ↔ ∃ q < Q, ∃ s < F, dd F x y (γ * Q + q) s = true := by
    intro γ; unfold SG DD; rw [bor_iff]; simp only [bor_iff]
  have hSG0 : SG F Q x y γ0 = true := (hSG γ0).2 ⟨q0, hq0, s0, hs0, hp⟩
  have hSGa : ∀ γ, γ0 < γ → SG F Q x y γ = false := by
    intro γ hγ
    by_contra hc
    rw [Bool.not_eq_false, hSG] at hc
    obtain ⟨q, hq, s, hs, h⟩ := hc
    rw [hab γ q s hq hs (Or.inl hγ)] at h; exact absurd h (by simp)
  have hU : ∀ γ < Q, U F Q x y γ = decide (γ = γ0) := by
    intro γ hγ
    unfold U NG
    rcases lt_trichotomy γ γ0 with h | rfl | h
    · have : snor Q γ (SG F Q x y) = false := by
        by_contra hc
        rw [Bool.not_eq_false, snor_iff] at hc
        rw [hc γ0 h hγ0] at hSG0; exact absurd hSG0 (by simp)
      simp [this, Nat.ne_of_lt h]
    · have : snor Q γ (SG F Q x y) = true := by
        rw [snor_iff]; intro i hi _; exact hSGa i hi
      simp [this, hSG0]
    · simp [hSGa γ h, Nat.ne_of_gt h]
  have hZ : ∀ q, Z F Q x y q = DD F x y (γ0 * Q + q) := by
    intro q; unfold Z A; exact bxs_sel Q γ0 _ _ hγ0 hU
  have hXS : ∀ q s, XS F Q x y q s = bit F x (γ0 * Q + q) s := by
    intro q s; unfold XS AX; exact bxs_sel Q γ0 _ _ hγ0 hU
  have hDS : ∀ q s, DS F Q x y q s = dd F x y (γ0 * Q + q) s := by
    intro q s; unfold DS AD; exact bxs_sel Q γ0 _ _ hγ0 hU
  have hZ0 : Z F Q x y q0 = true := by
    rw [hZ]; unfold DD; rw [bor_iff]; exact ⟨s0, hs0, hp⟩
  have hZa : ∀ q, q0 < q → q < Q → Z F Q x y q = false := by
    intro q hq hqQ
    by_contra hc
    rw [Bool.not_eq_false, hZ] at hc; unfold DD at hc; rw [bor_iff] at hc
    obtain ⟨s, hs, h⟩ := hc
    rw [hab γ0 q s hqQ hs (Or.inr (Or.inl ⟨rfl, hq⟩))] at h; exact absurd h (by simp)
  have hV : ∀ q < Q, V F Q x y q = decide (q = q0) := by
    intro q hq
    unfold V NZ
    rcases lt_trichotomy q q0 with h | rfl | h
    · have : snor Q q (Z F Q x y) = false := by
        by_contra hc
        rw [Bool.not_eq_false, snor_iff] at hc
        rw [hc q0 h hq0] at hZ0; exact absurd hZ0 (by simp)
      simp [this, Nat.ne_of_lt h]
    · have : snor Q q (Z F Q x y) = true := by
        rw [snor_iff]; intro i hi hiQ; exact hZa i hi hiQ
      simp [this, hZ0]
    · simp [hZa q h hq, Nat.ne_of_gt h]
  have hXB : ∀ s, XB F Q x y s = bit F x (γ0 * Q + q0) s := by
    intro s; unfold XB BX
    rw [bxs_sel Q q0 _ (fun q => XS F Q x y q s) hq0 hV, hXS]
  have hDB : ∀ s, DB F Q x y s = dd F x y (γ0 * Q + q0) s := by
    intro s; unfold DB BD
    rw [bxs_sel Q q0 _ (fun q => DS F Q x y q s) hq0 hV, hDS]
  have hT : ∀ s < F, T F Q x y s = decide (s = s0) := by
    intro s hs
    unfold T ND
    rcases lt_trichotomy s s0 with h | rfl | h
    · have : snor F s (DB F Q x y) = false := by
        by_contra hc
        rw [Bool.not_eq_false, snor_iff] at hc
        have := hc s0 h hs0
        rw [hDB, dd_eq] at this; rw [this] at hp; exact absurd hp (by simp)
      simp [this, Nat.ne_of_lt h]
    · have : snor F s (DB F Q x y) = true := by
        rw [snor_iff]; intro i hi hiF; rw [hDB]
        exact hab γ0 q0 i hq0 hiF (Or.inr (Or.inr ⟨rfl, rfl, hi⟩))
      have h2 : DB F Q x y s = true := by rw [hDB]; exact hp
      simp [this, h2]
    · simp [hDB, hab γ0 q0 s hq0 hs (Or.inr (Or.inr ⟨rfl, rfl, h⟩)), Nat.ne_of_gt h]
  unfold cmpOut E
  rw [bxs_sel F s0 _ _ hs0 hT, hXB]
  rfl
theorem cmpOut_eq_pf (F Q x y : ℕ) (hF : 0 < F) (hQ : 0 < Q) (hx : x < 2 ^ (Q * Q * F))
    (hy : y < 2 ^ (Q * Q * F)) : cmpOut F Q x y = decide (y < x) := by
  by_cases hxy : x = y
  · subst hxy; simp [cmpOut_eq_same]
  obtain ⟨p, hpN, hp, htop⟩ := exists_top _ x y hx hy hxy
  have hpd : p = ((p / F / Q) * Q + p / F % Q) * F + p % F := by
    rw [Nat.div_add_mod' (p / F) Q, Nat.div_add_mod' p F]
  have hγ : p / F / Q < Q := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc p < Q * Q * F := hpN
      _ = Q * (F * Q) := by ring
  rw [hpd] at hp htop
  rw [cmpOut_eq_top F Q x y _ _ _ (Nat.mod_lt _ hQ) (Nat.mod_lt _ hF) hγ hp htop, ← hpd]
  rw [← hpd] at hp htop
  cases hxp : x.testBit p <;> cases hyp : y.testBit p <;> simp [hxp, hyp] at hp ⊢
  · 
    have : x < y := Nat.lt_of_testBit p hxp hyp (fun j hj => by
      have := htop j hj; revert this; cases x.testBit j <;> cases y.testBit j <;> simp)
    omega
  · exact Nat.lt_of_testBit p hyp hxp (fun j hj => by
      have := htop j hj; revert this; cases x.testBit j <;> cases y.testBit j <;> simp)
theorem cnt_succ (n : ℕ) (f : ℕ → Bool) : cnt (n + 1) f = cnt n f + (if f n then 1 else 0) := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl
theorem cnt_ofFn (g : ℕ) (k : ℕ → ℕ) (p : ℕ → Bool) :
    cnt g (fun b => p (k b)) = (List.ofFn (fun b : Fin g => k b)).countP p := by
  induction g with
  | zero => simp [cnt]
  | succ g ih =>
    rw [cnt_succ, ih, List.ofFn_succ', List.concat_eq_append, List.countP_append]
    simp
theorem countP_lt_getElem (l : List ℕ) (hl : l.Pairwise (· < ·)) (i : ℕ) (hi : i < l.length) :
    l.countP (fun b => decide (b < l[i])) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.countP_cons, lt_self_iff_false, decide_false]
      rw [List.countP_eq_zero.2]
      · simp
      · intro b hb; have := hl.1 b hb; simp; omega
    · have hi' : i < t.length := by simpa using hi
      simp only [List.getElem_cons_succ, List.countP_cons]
      have hlt : a < t[i] := hl.1 _ (List.getElem_mem _)
      rw [ih hl.2 i hi']
      simp [hlt]
theorem rank_lt (g : ℕ) (k : ℕ → ℕ) (a b : ℕ) (hb : b < g) (h : k b < k a) :
    cnt g (fun c => decide (k c < k b)) < cnt g (fun c => decide (k c < k a)) := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, ?_, ?_⟩
    · simp [hb, h]
    · simp
  · intro c; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    intro hc; exact ⟨hc.1, lt_trans hc.2 h⟩
theorem selBit_eq_pf (g : ℕ) (k : ℕ → ℕ) (hk : ∀ a b, a < g → b < g → k a = k b → a = b)
    (q t : ℕ) (hq : q < g) :
    selBit g k q t =
      (((List.ofFn (fun a : Fin g => k a)).insertionSort (· ≤ ·)).getD q 0).testBit t := by
  set l := (List.ofFn (fun a : Fin g => k a)).insertionSort (· ≤ ·) with hl
  have hperm : l.Perm (List.ofFn (fun a : Fin g => k a)) := List.perm_insertionSort _ _
  have hlen : l.length = g := by rw [hperm.length_eq]; simp
  have hnd : (List.ofFn (fun a : Fin g => k a)).Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab; exact Fin.ext (hk a b a.2 b.2 hab)
  have hpw : l.Pairwise (· < ·) := by
    have h1 : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
    have h2 : l.Pairwise (· ≠ ·) := hperm.nodup_iff.2 hnd
    exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hql : q < l.length := by omega
  have hmem : l[q] ∈ List.ofFn (fun a : Fin g => k a) := hperm.subset (List.getElem_mem hql)
  rw [List.mem_ofFn] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hrank : cnt g (fun c => decide (k c < k a)) = q := by
    rw [cnt_ofFn g k (fun v => decide (v < k a)), ← hperm.countP_eq, ha]
    exact countP_lt_getElem l hpw q hql
  have huniq : ∀ b < g, cnt g (fun c => decide (k c < k b)) = q → b = a := by
    intro b hb hbq
    rcases lt_trichotomy (k b) (k a) with h | h | h
    · have := rank_lt g k a b hb h; omega
    · exact hk b a hb a.2 h
    · have := rank_lt g k b a a.2 h; omega
  unfold selBit
  rw [bxs_sel g a _ (fun a' => (k a').testBit t) a.2]
  · rw [List.getD_eq_getElem _ _ hql, ← ha]
  · intro b hb
    by_cases hba : b = a
    · subst hba; simp [hrank]
    · have : cnt g (fun c => decide (k c < k b)) ≠ q := fun h => hba (huniq b hb h)
      simp [this, hba]
end CS494S.Cmp
open CS494S.Cmp in
theorem solution (g : ℕ) (k : ℕ → ℕ) (hk : ∀ a b, a < g → b < g → k a = k b → a = b)
    (q t : ℕ) (hq : q < g) :
    selBit g k q t =
      (((List.ofFn (fun a : Fin g => k a)).insertionSort (· ≤ ·)).getD q 0).testBit t :=
  selBit_eq_pf g k hk q t hq
