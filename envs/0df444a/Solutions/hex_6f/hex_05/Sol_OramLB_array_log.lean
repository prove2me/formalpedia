-- Prove2me | solution 1 for OramLB.array_log
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T01:24:50.996494+00:00
-- url     : https://prove2.me/submissions/13d7279a-d005-4541-9cdf-64f65f4d34fa

import Mathlib
import Definitions.hex_05.hex_64.Def_OramLB
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace OramLB

namespace Prog
variable {Addr Cell State Out : Type} [DecidableEq Addr]

theorem run_frame (p : Prog Addr Cell State Out) (mem : Addr → Cell) (a : Addr)
    (ha : a ∉ (p.run mem).2.2.2) : (p.run mem).1 a = mem a := by
  induction p generalizing mem with
  | halt s o => rfl
  | probe b f q ih =>
    simp only [run, List.mem_cons, not_or] at ha ⊢
    rw [ih _ _ ha.2, Function.update_of_ne ha.1]

theorem run_agree (p : Prog Addr Cell State Out) (m1 m2 : Addr → Cell)
    (h : ∀ a ∈ (p.run m1).2.2.2, m1 a = m2 a) :
    (p.run m2).2 = (p.run m1).2 ∧ ∀ a ∈ (p.run m1).2.2.2, (p.run m2).1 a = (p.run m1).1 a := by
  induction p generalizing m1 m2 with
  | halt s o => exact ⟨rfl, by simp [run]⟩
  | probe b f q ih =>
    simp only [run, List.mem_cons] at h ⊢
    have hb : m1 b = m2 b := h b (Or.inl rfl)
    rw [← hb]
    have hu : ∀ a ∈ ((q (m1 b)).run (Function.update m1 b (f (m1 b)))).2.2.2,
        Function.update m1 b (f (m1 b)) a = Function.update m2 b (f (m1 b)) a := by
      intro a ha
      by_cases hab : a = b
      · subst hab; simp
      · rw [Function.update_of_ne hab, Function.update_of_ne hab]; exact h a (Or.inr ha)
    obtain ⟨h1, h2⟩ := ih (m1 b) _ _ hu
    refine ⟨by rw [h1], ?_⟩
    intro a ha
    by_cases hin : a ∈ ((q (m1 b)).run (Function.update m1 b (f (m1 b)))).2.2.2
    · exact h2 a hin
    · rcases ha with rfl | ha
      · have hin2 : a ∉ ((q (m1 a)).run (Function.update m2 a (f (m1 a)))).2.2.2 := by
          have hp := congrArg (fun x => x.2.2) h1
          rw [hp]; exact hin
        rw [run_frame _ _ _ hin, run_frame _ _ _ hin2]; simp
      · exact absurd ha hin

end Prog

namespace DS
variable {R Op Addr Cell State Out : Type} [DecidableEq Addr]

/-- Memory and state after running a list of operations. -/
def goFin (D : DS R Op Addr Cell State Out) (r : R) :
    (Addr → Cell) → State → List Op → (Addr → Cell) × State
  | mem, s, [] => (mem, s)
  | mem, s, op :: ops =>
      let x := (D.prog r s op).run mem
      D.goFin r x.1 x.2.1 ops

theorem go_length (D : DS R Op Addr Cell State Out) (r : R) (mem : Addr → Cell) (s : State)
    (ops : List Op) : (D.go r mem s ops).length = ops.length := by
  induction ops generalizing mem s with
  | nil => rfl
  | cons op ops ih => simp [go, ih]

theorem go_append (D : DS R Op Addr Cell State Out) (r : R) (mem : Addr → Cell) (s : State)
    (xs ys : List Op) : D.go r mem s (xs ++ ys) =
      D.go r mem s xs ++ D.go r (D.goFin r mem s xs).1 (D.goFin r mem s xs).2 ys := by
  induction xs generalizing mem s with
  | nil => rfl
  | cons op ops ih => simp [go, goFin, ih]

theorem go_frame (D : DS R Op Addr Cell State Out) (r : R) (mem : Addr → Cell) (s : State)
    (ops : List Op) (a : Addr) (ha : ∀ e ∈ D.go r mem s ops, a ∉ e.1) :
    (D.goFin r mem s ops).1 a = mem a := by
  induction ops generalizing mem s with
  | nil => rfl
  | cons op ops ih =>
    simp only [go, List.mem_cons, forall_eq_or_imp] at ha
    simp only [goFin]
    rw [ih _ _ ha.2, Prog.run_frame _ _ _ ha.1]

theorem go_agree (D : DS R Op Addr Cell State Out) (r : R) (m1 m2 : Addr → Cell) (s : State)
    (ops : List Op) (h : ∀ e ∈ D.go r m1 s ops, ∀ a ∈ e.1, m1 a = m2 a) :
    D.go r m2 s ops = D.go r m1 s ops := by
  induction ops generalizing m1 m2 s with
  | nil => rfl
  | cons op ops ih =>
    simp only [go, List.mem_cons, forall_eq_or_imp] at h ⊢
    obtain ⟨h1, h2⟩ := Prog.run_agree _ m1 m2 h.1
    rw [h1]
    congr 1
    apply ih
    intro e he a ha
    by_cases hin : a ∈ ((D.prog r s op).run m1).2.2.2
    · exact (h2 a hin).symm
    · have hin2 : a ∉ ((D.prog r s op).run m2).2.2.2 := by
        have hp := congrArg (fun x => x.2.2) h1
        rw [hp]; exact hin
      rw [Prog.run_frame _ _ _ hin, Prog.run_frame _ _ _ hin2]
      exact h.2 e he a ha

end DS
end OramLB


namespace OramLB

theorem countP_range_eq (n : ℕ) (f : ℕ → Bool) :
    (List.range n).countP f = ((Finset.range n).filter (fun x => f x = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hf : f n = true
    · rw [if_pos hf, Finset.card_insert_of_notMem (by simp)]; simp [hf]
    · rw [if_neg hf]; simp [hf]

section Comb
variable {Addr : Type} [DecidableEq Addr]

theorem probesFrom_pairwise (pat : List (List Addr)) (n : ℕ) :
    ((pat.zipIdx n).map fun x => x.1.map fun a => (x.2, a)).flatten.Pairwise
        (fun x y => x.1 ≤ y.1) ∧
      ∀ x ∈ ((pat.zipIdx n).map fun x => x.1.map fun a => (x.2, a)).flatten, n ≤ x.1 := by
  induction pat generalizing n with
  | nil => simp
  | cons l pat ih =>
    obtain ⟨h1, h2⟩ := ih (n+1)
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons]
    refine ⟨List.pairwise_append.2 ⟨?_, h1, ?_⟩, ?_⟩
    · rw [List.pairwise_map]; exact List.pairwise_of_forall (fun _ _ => le_refl n)
    · intro x hx y hy
      simp only [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      have := h2 y hy; simp only; omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_map] at hx
        obtain ⟨a, _, rfl⟩ := hx; simp
      · have := h2 x hx; omega

theorem mem_probes (pat : List (List Addr)) (i : ℕ) (l : List Addr) (a : Addr)
    (hl : pat[i]? = some l) (ha : a ∈ l) : (i, a) ∈ probes pat := by
  unfold probes
  rw [List.mem_flatten]
  refine ⟨l.map fun a => (i, a), ?_, List.mem_map.2 ⟨a, ha, rfl⟩⟩
  rw [List.mem_map]
  exact ⟨(l, i), List.mem_zipIdx_iff_getElem?.2 hl, rfl⟩

theorem pairwise_le_getLast {α : Type} (f : α → ℕ) (l : List α)
    (hl : l.Pairwise (fun x y => f x ≤ f y)) (y : α) (hy : y ∈ l) (x : α)
    (hx : l.getLast? = some x) : f y ≤ f x := by
  have hne : l ≠ [] := by rintro rfl; simp at hy
  rw [List.getLast?_eq_some_getLast hne] at hx
  obtain rfl := Option.some.inj hx
  have hsplit := List.dropLast_append_getLast hne
  rw [← hsplit] at hl hy
  rw [List.pairwise_append] at hl
  rw [List.mem_append] at hy
  rcases hy with hy | hy
  · exact hl.2.2 y hy _ (by simp)
  · simp at hy; rw [hy]

theorem card_le_itCount (k d j : ℕ) (hd : d < k) (pat : List (List Addr)) (S : Finset Addr)
    (hS : ∀ a ∈ S,
      (∃ i l, j * 2 ^ (k - d) ≤ i ∧ i < j * 2 ^ (k - d) + 2 ^ (k - d - 1) ∧
        pat[i]? = some l ∧ a ∈ l) ∧
      (∃ i l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ i ∧ i < (j + 1) * 2 ^ (k - d) ∧
        pat[i]? = some l ∧ a ∈ l)) :
    S.card ≤ itCount k d j pat := by
  have h2 : 2 ^ (k - d) = 2 * 2 ^ (k - d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k - d)]
  set h := 2 ^ (k - d - 1) with hh
  have hpos : 0 < h := by positivity
  set fl := probes pat with hfl
  have hpw := (probesFrom_pairwise pat 0).1
  have hsort : ∀ p q (hp : p < fl.length) (hq : q < fl.length), p < q → fl[p].1 ≤ fl[q].1 :=
    List.pairwise_iff_getElem.1 hpw
  let P : Addr → (ℕ × Addr) → Bool := fun a x => decide (x.2 = a ∧ j * 2 ^ (k - d) + h ≤ x.1)
  let pos : Addr → ℕ := fun a => fl.findIdx (P a)
  have hposlt : ∀ a ∈ S, pos a < fl.length := by
    intro a ha
    obtain ⟨i, l, hi1, hi2, hl, hal⟩ := (hS a ha).2
    apply List.findIdx_lt_length_of_exists
    exact ⟨(i, a), mem_probes pat i l a hl hal, by simp [P]; omega⟩
  have hposP : ∀ a (ha : a ∈ S), (fl[pos a]'(hposlt a ha)).2 = a ∧
      j * 2 ^ (k - d) + h ≤ (fl[pos a]'(hposlt a ha)).1 := by
    intro a ha
    have := List.findIdx_getElem (p := P a) (xs := fl) (w := hposlt a ha)
    simp only [P, decide_eq_true_eq] at this
    exact this
  unfold itCount
  rw [countP_range_eq]
  apply Finset.card_le_card_of_injOn pos
  · intro a ha
    have hq := hposlt a ha
    obtain ⟨hqa, hqi⟩ := hposP a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨hq, ?_⟩
    rw [List.getElem?_eq_getElem hq]
    obtain ⟨iL, lL, hL1, hL2, hlL, haL⟩ := (hS a ha).1
    obtain ⟨iR, lR, hR1, hR2, hlR, haR⟩ := (hS a ha).2
    generalize hz : fl[pos a] = z at hqa hqi ⊢
    obtain ⟨i, a'⟩ := z
    simp only at hqa hqi
    subst hqa
    simp only
    rw [Finset.mem_coe] at ha
    have hiR : i ≤ iR := by
      obtain ⟨pR, hpR, hpReq⟩ := List.mem_iff_getElem.1 (mem_probes pat iR lR a' hlR haR)
      have hle : pos a' ≤ pR := by
        by_contra hc
        push Not at hc
        have := List.not_of_lt_findIdx hc
        simp only [P, decide_eq_false_iff_not, not_and, not_le] at this
        rw [hpReq] at this
        have := this rfl
        simp only at this; omega
      rcases hle.lt_or_eq with hlt | heq
      · have := hsort _ _ hq hpR hlt; rw [hz, hpReq] at this; exact this
      · have : fl[pos a'] = fl[pR] := by simp only [heq]
        rw [hz, hpReq] at this
        simp only [Prod.mk.injEq] at this; omega
    set F := (List.filter (fun q => decide (q.2 = a')) (List.take (pos a') (probes pat))) with hF
    have hFlt : ∀ y ∈ F, y.1 < j * 2 ^ (k - d) + h := by
      intro y hy
      rw [hF, List.mem_filter] at hy
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.1 hy1
      rw [List.getElem_take] at hteq
      have htq : t < pos a' := by simp only [List.length_take] at ht; omega
      have := List.not_of_lt_findIdx htq
      simp only [P, decide_eq_false_iff_not, not_and, not_le] at this
      simp only [decide_eq_true_eq] at hy2
      have hh' := this
      rw [hteq] at hh'
      exact hh' hy2
    have hLin : (iL, a') ∈ F := by
      rw [hF, List.mem_filter]
      refine ⟨?_, by simp⟩
      obtain ⟨pL, hpL, hpLeq⟩ := List.mem_iff_getElem.1 (mem_probes pat iL lL a' hlL haL)
      have hlt : pL < pos a' := by
        by_contra hc
        push Not at hc
        rcases hc.lt_or_eq with hlt | heq
        · have := hsort _ _ hq hpL hlt; rw [hz, hpLeq] at this; simp only at this; omega
        · have : fl[pos a'] = fl[pL] := by simp only [heq]
          rw [hz, hpLeq] at this
          simp only [Prod.mk.injEq] at this; omega
      rw [List.mem_iff_getElem]
      exact ⟨pL, by simp only [List.length_take]; omega, by rw [List.getElem_take]; exact hpLeq⟩
    have hFpw : F.Pairwise (fun x y => x.1 ≤ y.1) :=
      (hpw.sublist (List.take_sublist _ _)).sublist (List.filter_sublist)
    obtain ⟨x, hx⟩ : ∃ x, F.getLast? = some x := by
      cases hc : F.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hc; rw [hc] at hLin; simp at hLin
      | some x => exact ⟨x, rfl⟩
    have hxF := List.mem_of_getLast? hx
    have hx1 := hFlt x hxF
    have hx2 := pairwise_le_getLast Prod.fst F hFpw _ hLin x hx
    rw [hx]
    obtain ⟨i', a''⟩ := x
    simp only at hx1 hx2 ⊢
    rw [decide_eq_true_eq, ← hh, h2]
    rw [h2] at hL1 hL2 hx1 hR1 hR2 hqi
    have e0 : (j + 1) * (2 * h) = j * (2 * h) + 2 * h := by ring
    have e1 : 2 * j * h = j * (2 * h) := by ring
    have e2 : (2 * j + 1) * h = j * (2 * h) + h := by ring
    have e3 : (2 * j + 1 + 1) * h = j * (2 * h) + 2 * h := by ring
    refine ⟨Nat.div_eq_of_lt_le (by omega) (by omega), Nat.div_eq_of_lt_le (by omega) (by omega),
      ?_⟩
    rw [Nat.div_eq_of_lt_le (k := 2 * j) (by omega) (by omega),
      Nat.div_eq_of_lt_le (k := 2 * j + 1) (by omega) (by omega)]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    have e1 : (fl[pos a]?).map Prod.snd = some a := by
      rw [List.getElem?_eq_getElem (hposlt a ha)]; simp [(hposP a ha).1]
    have e2 : (fl[pos b]?).map Prod.snd = some b := by
      rw [List.getElem?_eq_getElem (hposlt b hb)]; simp [(hposP b hb).1]
    rw [hab, e2] at e1
    exact (Option.some.inj e1).symm

end Comb
end OramLB


namespace OramLB

open Finset

/-- Partial functions with support of size at most `T`, generating-function bound. -/
theorem card_pf_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (T : ℕ) (x : ℝ)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ((univ.filter (fun f : α → Option β => (univ.filter (fun a => f a ≠ none)).card ≤ T)).card
      : ℝ) * x ^ T ≤ (1 + Fintype.card β * x) ^ Fintype.card α := by
  classical
  have hg : ∀ f : α → Option β,
      x ^ (univ.filter (fun a => f a ≠ none)).card = ∏ a, (if f a = none then 1 else x) := by
    intro f
    rw [Finset.prod_ite]; simp
  calc ((univ.filter (fun f : α → Option β =>
          (univ.filter (fun a => f a ≠ none)).card ≤ T)).card : ℝ) * x ^ T
        = ∑ f ∈ univ.filter (fun f : α → Option β =>
          (univ.filter (fun a => f a ≠ none)).card ≤ T), x ^ T := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ univ.filter (fun f : α → Option β =>
          (univ.filter (fun a => f a ≠ none)).card ≤ T),
          x ^ (univ.filter (fun a => f a ≠ none)).card := by
          apply Finset.sum_le_sum
          intro f hf
          rw [Finset.mem_filter] at hf
          exact pow_le_pow_of_le_one hx0.le hx1 hf.2
    _ ≤ ∑ f : α → Option β, x ^ (univ.filter (fun a => f a ≠ none)).card := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro _ _ _; positivity
    _ = ∑ f : α → Option β, ∏ a, (if f a = none then (1 : ℝ) else x) := by
          simp only [hg]
    _ = ∏ _a : α, ∑ o : Option β, (if o = none then (1 : ℝ) else x) := by
          rw [Fintype.prod_sum (fun (_ : α) (o : Option β) => if o = none then (1 : ℝ) else x)]
    _ = (1 + Fintype.card β * x) ^ Fintype.card α := by
          rw [Finset.prod_const, Fintype.sum_option]; simp

theorem one_add_inv_pow_le (N : ℕ) (hN : 0 < N) : (1 + 1 / (N : ℝ)) ^ N ≤ 3 := by
  have h1 : 1 + 1 / (N : ℝ) ≤ Real.exp (1 / N) := by
    have := Real.add_one_le_exp (1 / (N : ℝ)); linarith
  calc (1 + 1 / (N : ℝ)) ^ N ≤ (Real.exp (1 / N)) ^ N :=
        pow_le_pow_left₀ (by positivity) h1 N
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- Final arithmetic of the encoding bound. -/
theorem final_arith (m W a L r : ℕ) (h1 : 16 * m ≤ r * L) (h2 : 50 * W ≤ r * L) (h3 : 8 * a ≤ L)
    (hr : 1 ≤ r) (h4 : 1024 ≤ r * L) :
    4 * (2:ℝ) ^ m * (3 * 4 ^ W) * ((5 / 4) ^ L * (4 * 2 ^ r) ^ a) ≤ 2 ^ (r * L) := by
  have hra : 8 * (r * a) ≤ r * L := by nlinarith
  have hL : L ≤ r * L := by nlinarith
  have hexp : 11 + 3 * m + 6 * W + L + 6 * a + 3 * (r * a) ≤ 3 * (r * L) := by omega
  have f1 : (4:ℝ) ^ W = 2 ^ (2 * W) := by rw [pow_mul]; norm_num
  have f2 : ((4:ℝ) * 2 ^ r) ^ a = 2 ^ (2 * a + r * a) := by
    rw [pow_add, pow_mul, pow_mul, ← mul_pow]; norm_num
  rw [f1, f2]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3:ℕ) ≠ 0)]
  simp only [mul_pow, ← pow_mul, div_pow]
  have g : ((5:ℝ) ^ 3) ^ L / ((4:ℝ) ^ 3) ^ L ≤ 2 ^ L := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have g' : (5:ℝ) ^ (L * 3) / (4:ℝ) ^ (L * 3) ≤ 2 ^ L := by
    rw [mul_comm L 3, pow_mul, pow_mul]; exact g
  calc (4:ℝ) ^ 3 * 2 ^ (m * 3) * (3 ^ 3 * 2 ^ (2 * W * 3)) *
        (5 ^ (L * 3) / 4 ^ (L * 3) * 2 ^ ((2 * a + r * a) * 3))
      ≤ 2 ^ 6 * 2 ^ (m * 3) * (2 ^ 5 * 2 ^ (2 * W * 3)) * (2 ^ L * 2 ^ ((2 * a + r * a) * 3)) := by
        gcongr
        · norm_num
        · norm_num
    _ = 2 ^ (11 + 3 * m + 6 * W + L + 6 * a + 3 * (r * a)) := by
        simp only [pow_add]; ring
    _ ≤ 2 ^ (r * L * 3) := pow_le_pow_right₀ (by norm_num) (by omega)

end OramLB


namespace OramLB
open Finset

theorem pf_IT_le {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] (w τ : ℕ)
    (hC : Fintype.card C = 2 ^ w) (hA : Fintype.card A ≤ 2 ^ w) :
    ((univ.filter (fun f : A → Option C => (univ.filter (fun a => f a ≠ none)).card ≤ τ)).card
      : ℝ) ≤ 3 * 4 ^ (w * τ) := by
  have hx0 : (0:ℝ) < 1 / 4 ^ w := by positivity
  have hx1 : (1:ℝ) / 4 ^ w ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h := card_pf_le (α := A) (β := C) τ (1 / 4 ^ w) hx0 hx1
  rw [hC] at h
  have e : (1 : ℝ) + ((2 ^ w : ℕ) : ℝ) * (1 / 4 ^ w) = 1 + 1 / ((2 ^ w : ℕ) : ℝ) := by
    push_cast
    rw [show (4:ℝ) ^ w = 2 ^ w * 2 ^ w by rw [← mul_pow]; norm_num]
    field_simp
  rw [e] at h
  have h0 : (0:ℝ) ≤ 1 / ((2 ^ w : ℕ) : ℝ) := by positivity
  have h3 : (1 + 1 / ((2 ^ w : ℕ) : ℝ)) ^ Fintype.card A ≤ 3 :=
    le_trans (pow_le_pow_right₀ (by linarith) hA)
      (one_add_inv_pow_le (2 ^ w) (by positivity))
  have hpos : (0:ℝ) < (1 / 4 ^ w) ^ τ := by positivity
  have := le_trans h h3
  rw [← le_div_iff₀ hpos] at this
  calc _ ≤ 3 / (1 / 4 ^ w) ^ τ := this
    _ = 3 * 4 ^ (w * τ) := by rw [pow_mul, one_div, inv_pow, div_inv_eq_mul]

theorem pf_E_le {L : ℕ} {O : Type} [Fintype O] (r a : ℕ) (hO : Fintype.card O = 2 ^ r) :
    ((univ.filter (fun f : Fin L → Option O => (univ.filter (fun l => f l ≠ none)).card ≤ a)).card
      : ℝ) ≤ (5 / 4) ^ L * (4 * 2 ^ r) ^ a := by
  have hx0 : (0:ℝ) < 1 / (4 * 2 ^ r) := by positivity
  have hx1 : (1:ℝ) / (4 * 2 ^ r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1:ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    linarith
  have h := card_pf_le (α := Fin L) (β := O) a (1 / (4 * 2 ^ r)) hx0 hx1
  rw [hO, Fintype.card_fin] at h
  have e : (1 : ℝ) + ((2 ^ r : ℕ) : ℝ) * (1 / (4 * 2 ^ r)) = 5 / 4 := by
    push_cast; field_simp; ring
  rw [e] at h
  have hpos : (0:ℝ) < (1 / (4 * 2 ^ r)) ^ a := by positivity
  rw [← le_div_iff₀ hpos] at h
  calc _ ≤ (5 / 4) ^ L / (1 / (4 * 2 ^ r)) ^ a := h
    _ = (5 / 4) ^ L * (4 * 2 ^ r) ^ a := by rw [one_div, inv_pow, div_inv_eq_mul]

end OramLB


namespace OramLB
namespace DS
variable {R Op Addr Cell State Out : Type} [DecidableEq Addr]

/-- State after the first `s` operations. -/
def st1 (D : DS R Op Addr Cell State Out) (ρ : R) (s : ℕ) (ops : List Op) :
    (Addr → Cell) × State :=
  D.goFin ρ (D.init ρ).1 (D.init ρ).2 (ops.take s)

/-- Trace of the left block `[s, s+h)`. -/
def lgo (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ) (ops : List Op) :
    List (List Addr × Out) :=
  D.go ρ (D.st1 ρ s ops).1 (D.st1 ρ s ops).2 ((ops.drop s).take h)

/-- State after the first `s + h` operations (computed blockwise). -/
def st2 (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ) (ops : List Op) :
    (Addr → Cell) × State :=
  D.goFin ρ (D.st1 ρ s ops).1 (D.st1 ρ s ops).2 ((ops.drop s).take h)

/-- Trace of the right block `[s+h, s+2h)`. -/
def rgo (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ) (ops : List Op) :
    List (List Addr × Out) :=
  D.go ρ (D.st2 ρ s h ops).1 (D.st2 ρ s h ops).2 ((ops.drop (s + h)).take h)

theorem trace_split (D : DS R Op Addr Cell State Out) (ρ : R) (ops : List Op) (s h : ℕ)
    (hlen : s + 2 * h ≤ ops.length) (t : ℕ) (ht : t < h) :
    (D.trace ρ ops)[s + t]? = (D.lgo ρ s h ops)[t]? ∧
    (D.trace ρ ops)[s + h + t]? = (D.rgo ρ s h ops)[t]? := by
  unfold trace lgo rgo st2 st1
  have hA : (ops.take s).length = s := by simp; omega
  have hB : ((ops.drop s).take h).length = h := by simp; omega
  have hC : ((ops.drop (s + h)).take h).length = h := by simp; omega
  have e : ops.take s ++ ((ops.drop s).take h ++
      ((ops.drop (s + h)).take h ++ (ops.drop (s + h)).drop h)) = ops := by
    rw [List.take_append_drop, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  set A := ops.take s
  set B := (ops.drop s).take h
  set C := (ops.drop (s + h)).take h
  set E := (ops.drop (s + h)).drop h
  rw [← e, go_append, go_append, go_append]
  constructor
  · rw [List.getElem?_append_right (by rw [go_length]; omega), go_length, hA,
      List.getElem?_append_left (by rw [go_length]; omega)]
    congr 1; omega
  · rw [List.getElem?_append_right (by rw [go_length]; omega), go_length, hA,
      List.getElem?_append_right (by rw [go_length]; omega), go_length, hB,
      List.getElem?_append_left (by rw [go_length]; omega)]
    congr 1; omega

open Classical in
/-- Addresses probed both in the left and in the right block. -/
noncomputable def Sset [Fintype Addr] (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ)
    (ops : List Op) : Finset Addr :=
  Finset.univ.filter (fun a => (∃ e ∈ D.lgo ρ s h ops, a ∈ e.1) ∧ (∃ e ∈ D.rgo ρ s h ops, a ∈ e.1))

open Classical in
/-- The encoding of the planted values. -/
noncomputable def code [Fintype Addr] {L : ℕ} (D : DS R Op Addr Cell State Out) (ρ : R)
    (s h : ℕ) (σ : Fin L → ℕ) (ops : List Op) (bl : Fin L → Out) :
    State × (Addr → Option Cell) × (Fin L → Option Out) :=
  ((D.st2 ρ s h ops).2,
   fun a => if a ∈ D.Sset ρ s h ops then some ((D.st2 ρ s h ops).1 a) else none,
   fun l => if (D.answers ρ ops)[σ l]? = some (bl l) then none else some (bl l))

/-- The decoder. -/
def dec {L : ℕ} (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ) (σ : Fin L → ℕ)
    (ops0 : List Op) (o0 : Out) (c : State × (Addr → Option Cell) × (Fin L → Option Out)) :
    Fin L → Out :=
  fun l => match c.2.2 l with
  | some v => v
  | none => (((D.go ρ (fun a => (c.2.1 a).getD ((D.st1 ρ s ops0).1 a)) c.1
      ((ops0.drop (s + h)).take h))[σ l - (s + h)]?).map Prod.snd).getD o0

theorem dec_code [Fintype Addr] {L : ℕ} (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ)
    (σ : Fin L → ℕ) (ops ops0 : List Op) (hlen : s + 2 * h ≤ ops.length)
    (hpre : ops.take s = ops0.take s)
    (hrgt : (ops.drop (s + h)).take h = (ops0.drop (s + h)).take h)
    (hσ : ∀ l, s + h ≤ σ l ∧ σ l < s + 2 * h) (bl : Fin L → Out) (o0 : Out) :
    D.dec ρ s h σ ops0 o0 (D.code ρ s h σ ops bl) = bl := by
  classical
  funext l
  unfold dec code
  simp only
  by_cases hc : (D.answers ρ ops)[σ l]? = some (bl l)
  · rw [if_pos hc]
    simp only
    have hst1 : D.st1 ρ s ops0 = D.st1 ρ s ops := by unfold st1; rw [hpre]
    rw [hst1, ← hrgt]
    have hg : D.go ρ (fun a => (if a ∈ D.Sset ρ s h ops then some ((D.st2 ρ s h ops).1 a)
          else none).getD ((D.st1 ρ s ops).1 a)) (D.st2 ρ s h ops).2
          ((ops.drop (s + h)).take h) = D.rgo ρ s h ops := by
      unfold rgo
      apply go_agree
      intro e he a ha
      by_cases hS : a ∈ D.Sset ρ s h ops
      · rw [if_pos hS]; rfl
      · rw [if_neg hS]
        simp only [Option.getD_none]
        have hnl : ∀ e ∈ D.lgo ρ s h ops, a ∉ e.1 := by
          intro e' he' ha'
          apply hS
          unfold Sset
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨e', he', ha'⟩, ⟨e, he, ha⟩⟩
        exact go_frame D ρ _ _ _ a hnl
    rw [hg]
    obtain ⟨h1, h2⟩ := hσ l
    have ht := (D.trace_split ρ ops s h hlen (σ l - (s + h)) (by omega)).2
    rw [show s + h + (σ l - (s + h)) = σ l by omega] at ht
    rw [← ht]
    unfold answers at hc
    rw [List.getElem?_map] at hc
    rw [hc]; rfl
  · rw [if_neg hc]

theorem lgo_length (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ) (ops : List Op)
    (hlen : s + 2 * h ≤ ops.length) : (D.lgo ρ s h ops).length = h := by
  unfold lgo; rw [go_length]; simp; omega

theorem rgo_length (D : DS R Op Addr Cell State Out) (ρ : R) (s h : ℕ) (ops : List Op)
    (hlen : s + 2 * h ≤ ops.length) : (D.rgo ρ s h ops).length = h := by
  unfold rgo; rw [go_length]; simp; omega

theorem Sset_card_le [Fintype Addr] (D : DS R Op Addr Cell State Out) (ρ : R) (k d j : ℕ)
    (hd : d < k) (ops : List Op)
    (hlen : j * 2 ^ (k - d) + 2 * 2 ^ (k - d - 1) ≤ ops.length) :
    (D.Sset ρ (j * 2 ^ (k - d)) (2 ^ (k - d - 1)) ops).card ≤
      itCount k d j (D.pattern ρ ops) := by
  classical
  have h2 : 2 ^ (k - d) = 2 * 2 ^ (k - d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k - d)]
  apply card_le_itCount k d j hd
  intro a ha
  unfold Sset at ha
  rw [Finset.mem_filter] at ha
  obtain ⟨_, ⟨e, he, hae⟩, ⟨e', he', hae'⟩⟩ := ha
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 he
  obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.1 he'
  rw [lgo_length D ρ _ _ ops hlen] at ht
  rw [rgo_length D ρ _ _ ops hlen] at ht'
  have hs1 := (D.trace_split ρ ops _ _ hlen t ht).1
  have hs2 := (D.trace_split ρ ops _ _ hlen t' ht').2
  refine ⟨⟨j * 2 ^ (k - d) + t, _, by omega, by omega, ?_, hae⟩,
    ⟨j * 2 ^ (k - d) + 2 ^ (k - d - 1) + t', _, by omega, ?_, ?_, hae'⟩⟩
  · unfold pattern; rw [List.getElem?_map, hs1, List.getElem?_eq_getElem]; rfl
  · rw [add_mul, one_mul, h2]; omega
  · unfold pattern; rw [List.getElem?_map, hs2, List.getElem?_eq_getElem]; rfl

end DS
end OramLB


namespace OramLB
open Finset

open Classical in
/-- Number of planted queries answered incorrectly. -/
noncomputable def errCnt {R Op Addr Cell State Out : Type} [DecidableEq Addr] {L : ℕ}
    (D : DS R Op Addr Cell State Out) (ρ : R) (σ : Fin L → ℕ) (ops : List Op)
    (bl : Fin L → Out) : ℕ :=
  (univ.filter (fun l : Fin L => (D.answers ρ ops)[σ l]? ≠ some (bl l))).card

theorem key_bound {R Op Addr Cell State Out : Type} [Fintype Addr] [DecidableEq Addr]
    [Fintype Cell] [Fintype State] [Fintype Out]
    (D : DS R Op Addr Cell State Out) (ρ : R) (k m w r d j L t0 : ℕ) (hd : d < k)
    (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m) (hOut : Fintype.card Out = 2 ^ r)
    (plant : (Fin L → Out) → List Op)
    (hlen : ∀ b, j * 2 ^ (k - d) + 2 * 2 ^ (k - d - 1) ≤ (plant b).length)
    (hpre : ∀ b b', (plant b).take (j * 2 ^ (k - d)) = (plant b').take (j * 2 ^ (k - d)))
    (hrgt : ∀ b b', ((plant b).drop (j * 2 ^ (k - d) + 2 ^ (k - d - 1))).take (2 ^ (k - d - 1)) =
      ((plant b').drop (j * 2 ^ (k - d) + 2 ^ (k - d - 1))).take (2 ^ (k - d - 1)))
    (σ : Fin L → ℕ)
    (hσ : ∀ l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ σ l ∧
      σ l < j * 2 ^ (k - d) + 2 * 2 ^ (k - d - 1))
    (o0 : Out)
    (hX1 : 16 * m ≤ r * L) (hW : 50 * (w * (t0 - 1)) ≤ r * L) (hr : 1 ≤ r)
    (hX2 : 1024 ≤ r * L) :
    4 * ((univ.filter (fun b : Fin L → Out =>
      itCount k d j (D.pattern ρ (plant b)) < t0 ∧ 8 * errCnt D ρ σ (plant b) b ≤ L)).card : ℝ)
      ≤ 2 ^ (r * L) := by
  classical
  set s := j * 2 ^ (k - d) with hs
  set h := 2 ^ (k - d - 1) with hh
  set G := univ.filter (fun b : Fin L → Out =>
      itCount k d j (D.pattern ρ (plant b)) < t0 ∧ 8 * errCnt D ρ σ (plant b) b ≤ L)
  set PI := univ.filter (fun f : Addr → Option Cell =>
    (univ.filter (fun a => f a ≠ none)).card ≤ t0 - 1)
  set PE := univ.filter (fun f : Fin L → Option Out =>
    (univ.filter (fun l => f l ≠ none)).card ≤ L / 8)
  set CS := (univ : Finset State) ×ˢ (PI ×ˢ PE)
  have hcard : G.card ≤ CS.card := by
    apply Finset.card_le_card_of_injOn (fun b => D.code ρ s h σ (plant b) b)
    · intro b hb
      rw [Finset.mem_coe] at hb
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [CS, PI, PE, Finset.coe_product, Set.mem_prod, Finset.coe_filter,
        Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · unfold DS.code
        simp only
        have : (univ.filter (fun a => (if a ∈ D.Sset ρ s h (plant b) then
            some ((D.st2 ρ s h (plant b)).1 a) else none) ≠ none)) = D.Sset ρ s h (plant b) := by
          ext a; by_cases ha : a ∈ D.Sset ρ s h (plant b) <;> simp [ha]
        rw [this]
        have := D.Sset_card_le ρ k d j hd (plant b) (hlen b)
        rw [← hs, ← hh] at this
        omega
      · unfold DS.code
        simp only
        have : (univ.filter (fun l => (if (D.answers ρ (plant b))[σ l]? = some (b l) then none
            else some (b l)) ≠ none)).card = errCnt D ρ σ (plant b) b := by
          unfold errCnt
          congr 1; ext l; by_cases hl : (D.answers ρ (plant b))[σ l]? = some (b l) <;> simp [hl]
        rw [this]
        omega
    · intro b1 hb1 b2 hb2 heq
      simp only at heq
      have e1 := D.dec_code ρ s h σ (plant b1) (plant (fun _ => o0)) (hlen b1)
        (hpre _ _) (hrgt _ _) hσ b1 o0
      have e2 := D.dec_code ρ s h σ (plant b2) (plant (fun _ => o0)) (hlen b2)
        (hpre _ _) (hrgt _ _) hσ b2 o0
      rw [← e1, ← e2, heq]
  have hCS : (CS.card : ℝ) ≤ 2 ^ m * (3 * 4 ^ (w * (t0 - 1))) *
      ((5 / 4) ^ L * (4 * 2 ^ r) ^ (L / 8)) := by
    simp only [CS, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have h1 : ((Fintype.card State : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast hState
    have h2 := pf_IT_le (A := Addr) (C := Cell) w (t0 - 1) hCell hAddr
    have h3 := pf_E_le (L := L) (O := Out) r (L / 8) hOut
    rw [mul_assoc]
    gcongr
  have hfin := final_arith m (w * (t0 - 1)) (L / 8) L r hX1 hW (by omega) hr hX2
  have hG : (G.card : ℝ) ≤ CS.card := by exact_mod_cast hcard
  calc 4 * (G.card : ℝ) ≤ 4 * (2 ^ m * (3 * 4 ^ (w * (t0 - 1))) *
      ((5 / 4) ^ L * (4 * 2 ^ r) ^ (L / 8))) := by linarith
    _ ≤ 2 ^ (r * L) := by
      calc _ = 4 * (2:ℝ) ^ m * (3 * 4 ^ (w * (t0 - 1))) *
            ((5 / 4) ^ L * (4 * 2 ^ r) ^ (L / 8)) := by ring
        _ ≤ _ := hfin

end OramLB


namespace OramLB
open Finset

theorem uprob_eq (R : Type) [Fintype R] (E : R → Prop) [DecidablePred E] :
    uprob R E = ((univ.filter E).card : ℝ) / Fintype.card R := by
  unfold uprob; congr 3; ext; simp

theorem it_node_main {R Op Addr Cell State Out : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] [Fintype Out]
    (D : DS R Op Addr Cell State Out) (P : Problem Op Out) (k m w r d j L : ℕ)
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m) (hOut : Fintype.card Out = 2 ^ r)
    (hcorr : Correct D P (2 ^ k) (1 / 32)) (hsec : ITSecure D k (1 / 4))
    (hd : d < k) (hj : j < 2 ^ d)
    (plant : (Fin L → Out) → List Op) (hlen : ∀ b, (plant b).length = 2 ^ k)
    (hfix : ∀ b b' i, ¬ (j * 2 ^ (k - d) ≤ i ∧ i < j * 2 ^ (k - d) + 2 ^ (k - d - 1)) →
      (plant b)[i]? = (plant b')[i]?)
    (σ : Fin L → ℕ) (hσinj : Function.Injective σ)
    (hσ : ∀ l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ σ l ∧ σ l < (j + 1) * 2 ^ (k - d))
    (hq : ∀ b l, ∃ op, (plant b)[σ l]? = some op ∧ P.isQuery op)
    (hans : ∀ b l, P.spec ((plant b).take (σ l + 1)) = b l)
    (hX1 : 16 * m ≤ r * L) (hX2 : 1024 ≤ r * L)
    (y : List Op) (hy : y.length = 2 ^ k) :
    ((r * L : ℕ) : ℝ) / (200 * w) ≤ uexp R (fun ρ => (itCount k d j (D.pattern ρ y) : ℝ)) := by
  classical
  -- numerics
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0] at hX2; simp at hX2
    · exact h0
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at hX2; simp at hX2
    · exact h0
  have h2 : 2 ^ (k - d) = 2 * 2 ^ (k - d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k - d)]
  have hsk : j * 2 ^ (k - d) + 2 * 2 ^ (k - d - 1) ≤ 2 ^ k := by
    rw [← h2]
    have h' : (j + 1) * 2 ^ (k - d) ≤ 2 ^ d * 2 ^ (k - d) := Nat.mul_le_mul_right _ hj
    rw [← pow_add, Nat.add_sub_cancel' hd.le] at h'
    linarith [add_mul j 1 (2 ^ (k - d))]
  have hOutpos : 0 < Fintype.card Out := by rw [hOut]; positivity
  obtain ⟨o0⟩ : Nonempty Out := Fintype.card_pos_iff.1 hOutpos
  set X := r * L with hX
  set t0 := X / (50 * w) + 1 with ht0
  have hW : 50 * (w * (t0 - 1)) ≤ X := by
    rw [ht0, Nat.add_sub_cancel, ← mul_assoc]; exact Nat.mul_div_le X (50 * w)
  have ht0X : (X : ℝ) ≤ 50 * w * t0 := by
    have := Nat.lt_mul_div_succ X (by omega : 0 < 50 * w)
    rw [← ht0] at this
    exact_mod_cast this.le
  set s := j * 2 ^ (k - d) with hs
  set h := 2 ^ (k - d - 1) with hh
  have hlen' : ∀ b, s + 2 * h ≤ (plant b).length := fun b => by rw [hlen b]; exact hsk
  have hpre : ∀ b b', (plant b).take s = (plant b').take s := by
    intro b b'
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hi
    · exact hfix b b' i (by omega)
    · rfl
  have hrgt : ∀ b b', ((plant b).drop (s + h)).take h = ((plant b').drop (s + h)).take h := by
    intro b b'
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
    split_ifs with hi
    · exact hfix b b' _ (by omega)
    · rfl
  have hσ' : ∀ l, s + h ≤ σ l ∧ σ l < s + 2 * h := by
    intro l
    have e : (j + 1) * 2 ^ (k - d) = s + 2 * h := by rw [add_mul, one_mul, ← h2]
    have := hσ l
    rw [e] at this
    exact this
  set T : (Fin L → Out) → R → ℕ := fun b ρ => itCount k d j (D.pattern ρ (plant b)) with hT
  set E : (Fin L → Out) → R → ℕ := fun b ρ => errCnt D ρ σ (plant b) b with hE
  have hkey : ∀ ρ, 4 * ((univ.filter (fun b => T b ρ < t0 ∧ 8 * E b ρ ≤ L)).card : ℝ) ≤ 2 ^ X :=
    fun ρ => key_bound D ρ k m w r d j L t0 hd hCell hAddr hState hOut plant hlen' hpre hrgt σ
      hσ' o0 hX1 hW hr hX2
  have hRpos : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hwrong : ∀ b l, ((univ.filter (fun ρ => (D.answers ρ (plant b))[σ l]? ≠ some (b l))).card
      : ℝ) ≤ Fintype.card R / 32 := by
    intro b l
    obtain ⟨op, hop, hqop⟩ := hq b l
    have hc := hcorr (plant b) (hlen b) (σ l) op hop hqop
    rw [hans b l, uprob_eq, div_le_iff₀ hRpos] at hc
    linarith
  have hsumE : ∀ b, (∑ ρ, (E b ρ : ℝ)) ≤ L * Fintype.card R / 32 := by
    intro b
    have e1 : ∀ ρ, (E b ρ : ℝ) =
        ∑ l, if (D.answers ρ (plant b))[σ l]? ≠ some (b l) then (1:ℝ) else 0 := by
      intro ρ
      simp only [hE, errCnt]
      rw [Finset.card_filter]
      push_cast
      rfl
    simp only [e1]
    rw [Finset.sum_comm]
    calc ∑ l, ∑ ρ, (if (D.answers ρ (plant b))[σ l]? ≠ some (b l) then (1:ℝ) else 0)
        = ∑ l, ((univ.filter (fun ρ => (D.answers ρ (plant b))[σ l]? ≠ some (b l))).card : ℝ) := by
          congr 1; ext l; rw [Finset.card_filter]; push_cast; rfl
      _ ≤ ∑ _l : Fin L, (Fintype.card R : ℝ) / 32 := sum_le_sum (fun l _ => hwrong b l)
      _ = L * Fintype.card R / 32 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hLpos : (0:ℝ) < L := by exact_mod_cast hL
  have hbad : ∀ b, 4 * ((univ.filter (fun ρ => L < 8 * E b ρ)).card : ℝ) ≤ Fintype.card R := by
    intro b
    have h1 : ((univ.filter (fun ρ => L < 8 * E b ρ)).card : ℝ) * L ≤ ∑ ρ, 8 * (E b ρ : ℝ) := by
      calc _ = ∑ ρ ∈ univ.filter (fun ρ => L < 8 * E b ρ), (L:ℝ) := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ ρ ∈ univ.filter (fun ρ => L < 8 * E b ρ), 8 * (E b ρ : ℝ) := by
            apply sum_le_sum
            intro ρ hρ
            rw [mem_filter] at hρ
            exact_mod_cast hρ.2.le
        _ ≤ ∑ ρ, 8 * (E b ρ : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    rw [← mul_sum] at h1
    have h3 := hsumE b
    have h4 : (4 * ((univ.filter (fun ρ => L < 8 * E b ρ)).card : ℝ)) * L ≤
        Fintype.card R * L := by nlinarith
    exact le_of_mul_le_mul_right h4 hLpos
  have hcardB : (Fintype.card (Fin L → Out) : ℝ) = 2 ^ X := by
    rw [Fintype.card_fun, Fintype.card_fin, hOut, ← pow_mul]; push_cast; rfl
  have hsplit : ∀ b, ((univ.filter (fun ρ => T b ρ < t0)).card : ℝ) ≤
      (univ.filter (fun ρ => L < 8 * E b ρ)).card +
      (univ.filter (fun ρ => T b ρ < t0 ∧ 8 * E b ρ ≤ L)).card := by
    intro b
    have hsub : univ.filter (fun ρ => T b ρ < t0) ⊆ univ.filter (fun ρ => L < 8 * E b ρ) ∪
        univ.filter (fun ρ => T b ρ < t0 ∧ 8 * E b ρ ≤ L) := by
      intro ρ
      simp only [mem_filter, mem_union, mem_univ, true_and]
      intro hρ
      by_cases hh' : L < 8 * E b ρ
      · exact Or.inl hh'
      · exact Or.inr ⟨hρ, by omega⟩
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hswap : ∑ b, ((univ.filter (fun ρ => T b ρ < t0 ∧ 8 * E b ρ ≤ L)).card : ℝ) =
      ∑ ρ, ((univ.filter (fun b => T b ρ < t0 ∧ 8 * E b ρ ≤ L)).card : ℝ) := by
    simp only [card_filter]; push_cast; exact sum_comm
  have htot : ∑ b, ((univ.filter (fun ρ => T b ρ < t0)).card : ℝ) ≤
      ∑ _b : Fin L → Out, (Fintype.card R : ℝ) / 2 := by
    calc _ ≤ ∑ b, (((univ.filter (fun ρ => L < 8 * E b ρ)).card : ℝ) +
            (univ.filter (fun ρ => T b ρ < t0 ∧ 8 * E b ρ ≤ L)).card) :=
          sum_le_sum (fun b _ => hsplit b)
      _ = ∑ b, ((univ.filter (fun ρ => L < 8 * E b ρ)).card : ℝ) +
            ∑ ρ, ((univ.filter (fun b => T b ρ < t0 ∧ 8 * E b ρ ≤ L)).card : ℝ) := by
          rw [sum_add_distrib, hswap]
      _ ≤ ∑ _b : Fin L → Out, (Fintype.card R : ℝ) / 4 + ∑ _ρ : R, (2 ^ X : ℝ) / 4 := by
          gcongr with b _ ρ _
          · linarith [hbad b]
          · linarith [hkey ρ]
      _ = _ := by
          rw [sum_const, sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul,
            nsmul_eq_mul, hcardB]
          ring
  haveI : Nonempty Out := ⟨o0⟩
  obtain ⟨bs, _, hbs⟩ := exists_le_of_sum_le univ_nonempty htot
  have hgood : (1:ℝ) / 2 ≤ uprob R (fun ρ => t0 ≤ itCount k d j (D.pattern ρ (plant bs))) := by
    rw [uprob_eq, le_div_iff₀ hRpos]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset R)) (fun ρ => t0 ≤ T bs ρ)
    simp only [not_le, card_univ] at hc
    have hc' : ((univ.filter (fun ρ => t0 ≤ T bs ρ)).card : ℝ) +
        (univ.filter (fun ρ => T bs ρ < t0)).card = Fintype.card R := by exact_mod_cast hc
    have : ((univ.filter (fun ρ => t0 ≤ T bs ρ)).card : ℝ) ≥ Fintype.card R / 2 := by linarith
    simp only [hT] at this
    linarith
  have hsecy := hsec y (plant bs) hy (hlen bs) d j t0
  rw [abs_sub_le_iff] at hsecy
  have hpy : (1:ℝ) / 4 ≤ uprob R (fun ρ => t0 ≤ itCount k d j (D.pattern ρ y)) := by
    linarith [hsecy.2]
  rw [uprob_eq, le_div_iff₀ hRpos] at hpy
  unfold uexp
  rw [le_div_iff₀ hRpos]
  have hsumT : ((univ.filter (fun ρ => t0 ≤ itCount k d j (D.pattern ρ y))).card : ℝ) * t0 ≤
      ∑ ρ, (itCount k d j (D.pattern ρ y) : ℝ) := by
    calc _ = ∑ ρ ∈ univ.filter (fun ρ => t0 ≤ itCount k d j (D.pattern ρ y)), (t0:ℝ) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ρ ∈ univ.filter (fun ρ => t0 ≤ itCount k d j (D.pattern ρ y)),
            (itCount k d j (D.pattern ρ y) : ℝ) :=
          sum_le_sum (fun ρ hρ => by rw [mem_filter] at hρ; exact_mod_cast hρ.2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hwpos : (0:ℝ) < w := by exact_mod_cast hw
  have hfin : (X:ℝ) / (200 * w) ≤ t0 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have ht0pos : (0:ℝ) ≤ t0 := by positivity
  calc (X:ℝ) / (200 * w) * Fintype.card R ≤ t0 / 4 * Fintype.card R := by gcongr
    _ ≤ t0 * ((univ.filter (fun ρ => t0 ≤ itCount k d j (D.pattern ρ y))).card : ℝ) := by
        nlinarith [hpy]
    _ ≤ _ := by linarith [hsumT]

end OramLB


namespace OramLB
open Finset

theorem probes_length {Addr : Type} (pat : List (List Addr)) :
    (probes pat).length = (pat.map List.length).sum := by
  unfold probes
  rw [List.length_flatten, List.map_map]
  have : (List.length ∘ fun x : List Addr × ℕ => x.1.map fun a => (x.2, a)) =
      List.length ∘ Prod.fst := by funext x; simp
  rw [this, ← List.map_map, List.zipIdx_map_fst]

/-- uniqueness of the node to which a pair (i', i) is assigned -/
theorem node_unique (k d1 d2 j1 j2 i' i : ℕ) (h1 : d1 < k) (h2 : d2 < k)
    (c1 : i' / 2 ^ (k - d1) = j1 ∧ i / 2 ^ (k - d1) = j1 ∧ i' / 2 ^ (k - d1 - 1) ≠ i / 2 ^ (k - d1 - 1))
    (c2 : i' / 2 ^ (k - d2) = j2 ∧ i / 2 ^ (k - d2) = j2 ∧ i' / 2 ^ (k - d2 - 1) ≠ i / 2 ^ (k - d2 - 1)) :
    d1 = d2 ∧ j1 = j2 := by
  have key : ∀ da db jb : ℕ, da < k → db < k → da < db →
      (i' / 2 ^ (k - db) = jb ∧ i / 2 ^ (k - db) = jb) →
      i' / 2 ^ (k - da - 1) ≠ i / 2 ^ (k - da - 1) → False := by
    intro da db jb ha hb hab hc hn
    apply hn
    have e : 2 ^ (k - da - 1) = 2 ^ (k - db) * 2 ^ (db - da - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hc.1, hc.2]
  rcases lt_trichotomy d1 d2 with h | h | h
  · exact (key d1 d2 j2 h1 h2 h ⟨c2.1, c2.2.1⟩ c1.2.2).elim
  · subst h; exact ⟨rfl, c1.1.symm.trans c2.1⟩
  · exact (key d2 d1 j1 h2 h1 h ⟨c1.1, c1.2.1⟩ c2.2.2).elim

theorem sum_itCount_le {Addr : Type} [DecidableEq Addr] (k : ℕ) (pat : List (List Addr))
    (Ds : Finset ℕ) (hDs : ∀ d ∈ Ds, d < k) :
    ∑ d ∈ Ds, ∑ j ∈ range (2 ^ d), itCount k d j pat ≤ (pat.map List.length).sum := by
  classical
  rw [← probes_length]
  set fl := probes pat
  -- predicate
  let pr : ℕ → ℕ → ℕ → Bool := fun d j p =>
    match fl[p]? with
    | none => false
    | some (i, a) =>
      match ((fl.take p).filter fun q => decide (q.2 = a)).getLast? with
      | none => false
      | some (i', _) =>
        decide (i' / 2 ^ (k - d) = j ∧ i / 2 ^ (k - d) = j ∧
          i' / 2 ^ (k - d - 1) ≠ i / 2 ^ (k - d - 1))
  have hit : ∀ d j, itCount k d j pat = ∑ p ∈ range fl.length, if pr d j p = true then 1 else 0 := by
    intro d j
    unfold itCount
    rw [countP_range_eq, card_filter]
    rfl
  have hpr : ∀ d j p, pr d j p = true → ∃ i i', i' / 2 ^ (k - d) = j ∧ i / 2 ^ (k - d) = j ∧
      i' / 2 ^ (k - d - 1) ≠ i / 2 ^ (k - d - 1) ∧
      (∀ d' j', pr d' j' p = true → i' / 2 ^ (k - d') = j' ∧ i / 2 ^ (k - d') = j' ∧
        i' / 2 ^ (k - d' - 1) ≠ i / 2 ^ (k - d' - 1)) := by
    intro d j p hp
    simp only [pr] at hp ⊢
    split at hp
    · exact absurd hp (by simp)
    · rename_i i a _
      split at hp
      · exact absurd hp (by simp)
      · rename_i i' _ _
        simp only [decide_eq_true_eq] at hp
        refine ⟨i, i', hp.1, hp.2.1, hp.2.2, ?_⟩
        intro d' j' hp'
        simpa using hp'
  simp only [hit]
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
  calc _ ≤ ∑ _p ∈ range fl.length, 1 := by
        apply sum_le_sum
        intro p _
        rw [Finset.sum_sigma', ← card_filter]
        apply Finset.card_le_one.2
        rintro ⟨d1, j1⟩ ha ⟨d2, j2⟩ hb
        rw [mem_filter, mem_sigma, mem_range] at ha hb
        obtain ⟨i, i', c1a, c1b, c1c, hall⟩ := hpr d1 j1 p ha.2
        have c2 := hall d2 j2 hb.2
        obtain ⟨rfl, rfl⟩ := node_unique k d1 d2 j1 j2 i' i (hDs _ ha.1.1) (hDs _ hb.1.1)
          ⟨c1a, c1b, c1c⟩ c2
        rfl
    _ = fl.length := by simp

end OramLB


namespace OramLB
open Finset

theorem main_generic {R Op Addr Cell State Out : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] [Fintype Out]
    (D : DS R Op Addr Cell State Out) (P : Problem Op Out) (k m w r : ℕ)
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m) (hOut : Fintype.card Out = 2 ^ r)
    (hcorr : Correct D P (2 ^ k) (1 / 32)) (hsec : ITSecure D k (1 / 4))
    (y : List Op) (hy : y.length = 2 ^ k) (Ds : Finset ℕ)
    (hDs : ∀ d ∈ Ds, d < k ∧ 16 * m ≤ r * 2 ^ (k - d - 1) ∧ 1024 ≤ r * 2 ^ (k - d - 1))
    (hplant : ∀ d ∈ Ds, ∀ j < 2 ^ d, ∃ plant : (Fin (2 ^ (k - d - 1)) → Out) → List Op,
      ∃ σ : Fin (2 ^ (k - d - 1)) → ℕ,
      (∀ b, (plant b).length = 2 ^ k) ∧
      (∀ b b' i, ¬ (j * 2 ^ (k - d) ≤ i ∧ i < j * 2 ^ (k - d) + 2 ^ (k - d - 1)) →
        (plant b)[i]? = (plant b')[i]?) ∧
      Function.Injective σ ∧
      (∀ l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ σ l ∧ σ l < (j + 1) * 2 ^ (k - d)) ∧
      (∀ b l, ∃ op, (plant b)[σ l]? = some op ∧ P.isQuery op) ∧
      (∀ b l, P.spec ((plant b).take (σ l + 1)) = b l)) :
    (Ds.card : ℝ) * (2 ^ k * r) / (400 * w) ≤ uexp R (fun ρ => (D.cost ρ y : ℝ)) := by
  have hwpos : (0:ℝ) < w := by exact_mod_cast hw
  have hRpos : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hnode : ∀ d ∈ Ds, ∀ j ∈ range (2 ^ d),
      ((r * 2 ^ (k - d - 1) : ℕ) : ℝ) / (200 * w) ≤
        uexp R (fun ρ => (itCount k d j (D.pattern ρ y) : ℝ)) := by
    intro d hd j hj
    rw [mem_range] at hj
    obtain ⟨plant, σ, h1, h2, h3, h4, h5, h6⟩ := hplant d hd j hj
    exact it_node_main D P k m w r d j _ hw hCell hAddr hState hOut hcorr hsec (hDs d hd).1 hj
      plant h1 h2 σ h3 h4 h5 h6 (hDs d hd).2.1 (hDs d hd).2.2 y hy
  have hcost : ∀ ρ, (∑ d ∈ Ds, ∑ j ∈ range (2 ^ d), (itCount k d j (D.pattern ρ y) : ℝ)) ≤
      (D.cost ρ y : ℝ) := by
    intro ρ
    have := sum_itCount_le k (D.pattern ρ y) Ds (fun d hd => (hDs d hd).1)
    unfold DS.cost
    exact_mod_cast this
  have hlin : uexp R (fun ρ => ∑ d ∈ Ds, ∑ j ∈ range (2 ^ d),
      (itCount k d j (D.pattern ρ y) : ℝ)) = ∑ d ∈ Ds, ∑ j ∈ range (2 ^ d),
      uexp R (fun ρ => (itCount k d j (D.pattern ρ y) : ℝ)) := by
    unfold uexp
    rw [Finset.sum_comm, Finset.sum_div]
    congr 1; ext d
    rw [Finset.sum_comm, Finset.sum_div]
  have hmono : uexp R (fun ρ => ∑ d ∈ Ds, ∑ j ∈ range (2 ^ d),
      (itCount k d j (D.pattern ρ y) : ℝ)) ≤ uexp R (fun ρ => (D.cost ρ y : ℝ)) := by
    unfold uexp
    exact div_le_div_of_nonneg_right (sum_le_sum (fun ρ _ => hcost ρ)) hRpos.le
  rw [hlin] at hmono
  refine le_trans ?_ hmono
  have hper : ∀ d ∈ Ds, (2 ^ k * r : ℝ) / (400 * w) ≤
      ∑ j ∈ range (2 ^ d), uexp R (fun ρ => (itCount k d j (D.pattern ρ y) : ℝ)) := by
    intro d hd
    calc (2 ^ k * r : ℝ) / (400 * w) = ∑ _j ∈ range (2 ^ d),
          ((r * 2 ^ (k - d - 1) : ℕ) : ℝ) / (200 * w) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          have e : (2:ℝ) ^ k = 2 ^ d * 2 ^ (k - d - 1) * 2 := by
            rw [← pow_add, ← pow_succ]; congr 1; have := (hDs d hd).1; omega
          push_cast
          rw [e]; field_simp; ring
      _ ≤ _ := sum_le_sum (hnode d hd)
  calc (Ds.card : ℝ) * (2 ^ k * r) / (400 * w) = ∑ _d ∈ Ds, (2 ^ k * r : ℝ) / (400 * w) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum hper

end OramLB


namespace OramLB

section Block
variable {Op β : Type}

theorem block_len (A Q Z : List Op) (P : List Op) :
    (A ++ (P ++ (Q ++ Z))).length = A.length + P.length + Q.length + Z.length := by
  simp; omega

theorem block_fix (A Q Z : List Op) (P P' : List Op) (hP : P.length = P'.length) (i : ℕ)
    (hi : ¬ (A.length ≤ i ∧ i < A.length + P.length)) :
    (A ++ (P ++ (Q ++ Z)))[i]? = (A ++ (P' ++ (Q ++ Z)))[i]? := by
  by_cases h1 : i < A.length
  · rw [List.getElem?_append_left h1, List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (l₁ := A) (l₂ := P ++ (Q ++ Z)) (by omega),
      List.getElem?_append_right (l₁ := A) (l₂ := P' ++ (Q ++ Z)) (by omega)]
    rw [List.getElem?_append_right (l₁ := P) (by omega),
      List.getElem?_append_right (l₁ := P') (by omega), hP]

theorem block_right (A Q Z : List Op) (P : List Op) (t : ℕ) (ht : t < Q.length) :
    (A ++ (P ++ (Q ++ Z)))[A.length + P.length + t]? = Q[t]? := by
  rw [← List.append_assoc, show A.length + P.length + t = (A ++ P).length + t by simp,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left ht]

theorem block_take (A Q Z : List Op) (P : List Op) (t : ℕ) (ht : t < Q.length) :
    (A ++ (P ++ (Q ++ Z))).take (A.length + P.length + t + 1) = A ++ (P ++ Q.take (t + 1)) := by
  rw [List.take_append, List.take_of_length_le (by omega), List.take_append,
    List.take_of_length_le (by omega), List.take_append_of_le_length (by omega)]
  congr 3; omega

end Block

/-! Stack and queue dynamics. -/

theorem stack_pushes {r : ℕ} (st : List (Fin (2 ^ r))) (vs : List (Fin (2 ^ r))) :
    List.foldl (fun st op => match op with
      | SQOp.push v => v :: st
      | SQOp.pop => st.tail) st (vs.map SQOp.push) = vs.reverse ++ st := by
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.foldl_cons]; rw [ih]; simp

theorem stack_pops {r : ℕ} (st : List (Fin (2 ^ r))) (t : ℕ) :
    List.foldl (fun st op => match op with
      | SQOp.push v => v :: st
      | SQOp.pop => st.tail) st (List.replicate t (SQOp.pop : SQOp r)) = st.drop t := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.foldl_cons]; simp only; rw [ih, List.drop_tail]

theorem queue_pushes {r : ℕ} (q : List (Fin (2 ^ r))) (vs : List (Fin (2 ^ r))) :
    List.foldl (fun q op => match op with
      | SQOp.push v => q ++ [v]
      | SQOp.pop => q.tail) q (vs.map SQOp.push) = q ++ vs := by
  induction vs generalizing q with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons, List.foldl_cons]; rw [ih]; simp

theorem queue_pops {r : ℕ} (q : List (Fin (2 ^ r))) (t : ℕ) :
    List.foldl (fun q op => match op with
      | SQOp.push v => q ++ [v]
      | SQOp.pop => q.tail) q (List.replicate t (SQOp.pop : SQOp r)) = q.drop t := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.foldl_cons]; simp only; rw [ih, List.drop_tail]

theorem sqHard_double (r n : ℕ) :
    sqHard r (2 * (n + 1)) = sqHard r (2 * n) ++ [SQOp.push (zeroWord r), SQOp.pop] := by
  unfold sqHard
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append]
  congr 2
  · simp
  · congr 1; rw [if_neg (by omega)]

theorem queue_sqHard_even (r n : ℕ) : queueContent (sqHard r (2 * n)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold queueContent at ih ⊢
    rw [sqHard_double, List.foldl_append, ih]
    rfl

theorem sqHard_take (r N s : ℕ) (hs : s ≤ N) : (sqHard r N).take s = sqHard r s := by
  unfold sqHard
  rw [← List.map_take, List.take_range, min_eq_left hs]

theorem stack_fold {r : ℕ} (A : List (SQOp r)) (vs : List (Fin (2 ^ r))) (t : ℕ) :
    stackContent (A ++ (vs.map SQOp.push ++ List.replicate t SQOp.pop)) =
      (vs.reverse ++ stackContent A).drop t := by
  unfold stackContent
  rw [List.foldl_append, List.foldl_append]
  generalize List.foldl _ [] A = st
  induction vs generalizing st with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, List.reverse_nil, List.nil_append]
    induction t generalizing st with
    | zero => rfl
    | succ t ih => rw [List.replicate_succ, List.foldl_cons]; simp only; rw [ih, List.drop_tail]
  | cons v vs ih =>
    simp only [List.map_cons, List.foldl_cons]; rw [ih]; simp

theorem queue_fold {r : ℕ} (A : List (SQOp r)) (vs : List (Fin (2 ^ r))) (t : ℕ) :
    queueContent (A ++ (vs.map SQOp.push ++ List.replicate t SQOp.pop)) =
      (queueContent A ++ vs).drop t := by
  unfold queueContent
  rw [List.foldl_append, List.foldl_append]
  generalize List.foldl _ [] A = st
  induction vs generalizing st with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, List.append_nil]
    induction t generalizing st with
    | zero => rfl
    | succ t ih => rw [List.replicate_succ, List.foldl_cons]; simp only; rw [ih, List.drop_tail]
  | cons v vs ih =>
    simp only [List.map_cons, List.foldl_cons]; rw [ih]; simp

end OramLB


namespace OramLB
open Finset

theorem node_fits (k d j : ℕ) (hd : d < k) (hj : j < 2 ^ d) :
    2 ^ (k - d) = 2 * 2 ^ (k - d - 1) ∧ j * 2 ^ (k - d) + 2 * 2 ^ (k - d - 1) ≤ 2 ^ k ∧
    (j + 1) * 2 ^ (k - d) = j * 2 ^ (k - d) + 2 * 2 ^ (k - d - 1) := by
  have h2 : 2 ^ (k - d) = 2 * 2 ^ (k - d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k - d)]
  refine ⟨h2, ?_, by rw [add_mul, one_mul, ← h2]⟩
  rw [← h2]
  have h' : (j + 1) * 2 ^ (k - d) ≤ 2 ^ d * 2 ^ (k - d) := Nat.mul_le_mul_right _ hj
  rw [← pow_add, Nat.add_sub_cancel' hd.le] at h'
  linarith [add_mul j 1 (2 ^ (k - d))]

theorem sqHard_length (r N : ℕ) : (sqHard r N).length = N := by simp [sqHard]

theorem stack_plant (r k d j : ℕ) (hd : d < k) (hj : j < 2 ^ d) :
    ∃ plant : (Fin (2 ^ (k - d - 1)) → Fin (2 ^ r)) → List (SQOp r),
      ∃ σ : Fin (2 ^ (k - d - 1)) → ℕ,
      (∀ b, (plant b).length = 2 ^ k) ∧
      (∀ b b' i, ¬ (j * 2 ^ (k - d) ≤ i ∧ i < j * 2 ^ (k - d) + 2 ^ (k - d - 1)) →
        (plant b)[i]? = (plant b')[i]?) ∧
      Function.Injective σ ∧
      (∀ l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ σ l ∧ σ l < (j + 1) * 2 ^ (k - d)) ∧
      (∀ b l, ∃ op, (plant b)[σ l]? = some op ∧ (stackProblem r).isQuery op) ∧
      (∀ b l, (stackProblem r).spec ((plant b).take (σ l + 1)) = b l) := by
  obtain ⟨h2, hfit, hj1⟩ := node_fits k d j hd hj
  set s := j * 2 ^ (k - d) with hs
  set h := 2 ^ (k - d - 1) with hh
  set A := (sqHard r (2 ^ k)).take s with hA
  set Q := List.replicate h (SQOp.pop : SQOp r) with hQ
  set Z := (sqHard r (2 ^ k)).drop (s + 2 * h) with hZ
  have hAl : A.length = s := by rw [hA, List.length_take, sqHard_length]; omega
  have hQl : Q.length = h := by simp [hQ]
  have hZl : Z.length = 2 ^ k - (s + 2 * h) := by rw [hZ, List.length_drop, sqHard_length]
  have hPl : ∀ b : Fin h → Fin (2 ^ r), (List.ofFn (fun l => SQOp.push (b l))).length = h := by
    intro b; simp
  refine ⟨fun b => A ++ (List.ofFn (fun l => SQOp.push (b l)) ++ (Q ++ Z)),
    fun l => s + h + (h - 1 - l), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; rw [block_len, hAl, hPl, hQl, hZl]; omega
  · intro b b' i hi
    apply block_fix
    · rw [hPl, hPl]
    · rw [hAl, hPl]; exact hi
  · intro l1 l2 he; simp only at he; ext; have := l1.2; have := l2.2; omega
  · intro l; have := l.2; simp only; rw [hj1]; omega
  · intro b l
    refine ⟨SQOp.pop, ?_, rfl⟩
    have := l.2
    have e := block_right A Q Z (List.ofFn (fun l => SQOp.push (b l))) (h - 1 - l) (by omega)
    rw [hAl, hPl] at e
    simp only
    rw [e, hQ, List.getElem?_replicate, if_pos (by omega)]
  · intro b l
    have hl := l.2
    have e := block_take A Q Z (List.ofFn (fun l => SQOp.push (b l))) (h - 1 - l) (by omega)
    rw [hAl, hPl] at e
    simp only
    rw [e, hQ, List.take_replicate, min_eq_left (by omega), List.replicate_succ',
      ← List.append_assoc, ← List.append_assoc]
    unfold stackProblem
    simp only
    rw [List.dropLast_concat]
    have hof : (List.ofFn fun l => SQOp.push (b l)) = (List.ofFn b).map SQOp.push := by
      rw [List.map_ofFn]; rfl
    rw [hof, List.append_assoc, stack_fold,
      List.head?_drop, List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by simp; omega), List.getElem?_ofFn]
    simp only [List.length_ofFn]
    rw [dif_pos (by omega)]
    simp only [Option.getD_some]
    congr 1; ext; simp; omega

theorem queue_plant (r k d j : ℕ) (hd : d < k) (hj : j < 2 ^ d) :
    ∃ plant : (Fin (2 ^ (k - d - 1)) → Fin (2 ^ r)) → List (SQOp r),
      ∃ σ : Fin (2 ^ (k - d - 1)) → ℕ,
      (∀ b, (plant b).length = 2 ^ k) ∧
      (∀ b b' i, ¬ (j * 2 ^ (k - d) ≤ i ∧ i < j * 2 ^ (k - d) + 2 ^ (k - d - 1)) →
        (plant b)[i]? = (plant b')[i]?) ∧
      Function.Injective σ ∧
      (∀ l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ σ l ∧ σ l < (j + 1) * 2 ^ (k - d)) ∧
      (∀ b l, ∃ op, (plant b)[σ l]? = some op ∧ (queueProblem r).isQuery op) ∧
      (∀ b l, (queueProblem r).spec ((plant b).take (σ l + 1)) = b l) := by
  obtain ⟨h2, hfit, hj1⟩ := node_fits k d j hd hj
  set s := j * 2 ^ (k - d) with hs
  set h := 2 ^ (k - d - 1) with hh
  set A := (sqHard r (2 ^ k)).take s with hA
  set Q := List.replicate h (SQOp.pop : SQOp r) with hQ
  set Z := (sqHard r (2 ^ k)).drop (s + 2 * h) with hZ
  have hAl : A.length = s := by rw [hA, List.length_take, sqHard_length]; omega
  have hQl : Q.length = h := by simp [hQ]
  have hZl : Z.length = 2 ^ k - (s + 2 * h) := by rw [hZ, List.length_drop, sqHard_length]
  have hPl : ∀ b : Fin h → Fin (2 ^ r), (List.ofFn (fun l => SQOp.push (b l))).length = h := by
    intro b; simp
  refine ⟨fun b => A ++ (List.ofFn (fun l => SQOp.push (b l)) ++ (Q ++ Z)),
    fun l => s + h + l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; rw [block_len, hAl, hPl, hQl, hZl]; omega
  · intro b b' i hi
    apply block_fix
    · rw [hPl, hPl]
    · rw [hAl, hPl]; exact hi
  · intro l1 l2 he; simp only at he; ext; have := l1.2; have := l2.2; omega
  · intro l; have := l.2; simp only; rw [hj1]; omega
  · intro b l
    refine ⟨SQOp.pop, ?_, rfl⟩
    have := l.2
    have e := block_right A Q Z (List.ofFn (fun l => SQOp.push (b l))) l (by omega)
    rw [hAl, hPl] at e
    simp only
    rw [e, hQ, List.getElem?_replicate, if_pos (by omega)]
  · intro b l
    have hl := l.2
    have e := block_take A Q Z (List.ofFn (fun l => SQOp.push (b l))) l (by omega)
    rw [hAl, hPl] at e
    simp only
    rw [e, hQ, List.take_replicate, min_eq_left (by omega), List.replicate_succ',
      ← List.append_assoc, ← List.append_assoc]
    unfold queueProblem
    simp only
    rw [List.dropLast_concat]
    have hof : (List.ofFn fun l => SQOp.push (b l)) = (List.ofFn b).map SQOp.push := by
      rw [List.map_ofFn]; rfl
    have hA0 : queueContent A = [] := by
      rw [hA, sqHard_take _ _ _ (by omega), hs, h2, ← mul_assoc, mul_comm j 2, mul_assoc]
      exact queue_sqHard_even r _
    rw [hof, List.append_assoc, queue_fold, hA0, List.nil_append,
      List.head?_drop, List.getElem?_ofFn]
    rw [dif_pos (by omega)]
    simp only [Option.getD_some]


theorem stack_main_proof {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 1 ≤ k) (D : DS R (SQOp r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (stackProblem r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4)) :
    ((sqDepths k m r).card : ℝ) * (2 ^ k * r) / (400 * w) ≤
      uexp R (fun ρ => (D.cost ρ (sqHard r (2 ^ k)) : ℝ)) := by
  apply main_generic D (stackProblem r) k m w r hw hCell hAddr hState (by simp) hcorr hsec
    _ (sqHard_length _ _)
  · intro d hd
    unfold sqDepths at hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨hd.1, hd.2.1, hd.2.2⟩
  · intro d hd j hj
    unfold sqDepths at hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact stack_plant r k d j hd.1 hj

theorem queue_main_proof {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 1 ≤ k) (D : DS R (SQOp r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (queueProblem r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4)) :
    ((sqDepths k m r).card : ℝ) * (2 ^ k * r) / (400 * w) ≤
      uexp R (fun ρ => (D.cost ρ (sqHard r (2 ^ k)) : ℝ)) := by
  apply main_generic D (queueProblem r) k m w r hw hCell hAddr hState (by simp) hcorr hsec
    _ (sqHard_length _ _)
  · intro d hd
    unfold sqDepths at hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨hd.1, hd.2.1, hd.2.2⟩
  · intro d hd j hj
    unfold sqDepths at hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact queue_plant r k d j hd.1 hj

end OramLB


namespace OramLB
open Finset

theorem arr_last_write {n r : ℕ} (a : Fin n) (x : Fin (2 ^ r)) (ys zs : List (ArrOp n r))
    (hz : ∀ op ∈ zs, ∀ y, op ≠ ArrOp.write a y) :
    arrValue a (ys ++ [ArrOp.write a x] ++ zs) = x := by
  unfold arrValue
  rw [List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  induction zs with
  | nil => rfl
  | cons op zs ih =>
    rw [List.foldl_cons]
    have h1 := hz op (by simp)
    have h2 : ∀ op ∈ zs, ∀ y, op ≠ ArrOp.write a y := fun o ho => hz o (by simp [ho])
    cases op with
    | write b y =>
      have : b ≠ a := by intro hb; subst hb; exact h1 y rfl
      simp only [if_neg this]; exact ih h2
    | read b => exact ih h2

theorem arrHard_length (n r N : ℕ) (h0 : 0 < n) : (arrHard n r N h0).length = N := by
  simp [arrHard]

theorem array_plant (r k d j : ℕ) (hk : 2 ≤ k) (hd : d < k) (hj : j < 2 ^ d) :
    ∃ plant : (Fin (2 ^ (k - d - 1)) → Fin (2 ^ r)) → List (ArrOp (2 ^ (k - 1)) r),
      ∃ σ : Fin (2 ^ (k - d - 1)) → ℕ,
      (∀ b, (plant b).length = 2 ^ k) ∧
      (∀ b b' i, ¬ (j * 2 ^ (k - d) ≤ i ∧ i < j * 2 ^ (k - d) + 2 ^ (k - d - 1)) →
        (plant b)[i]? = (plant b')[i]?) ∧
      Function.Injective σ ∧
      (∀ l, j * 2 ^ (k - d) + 2 ^ (k - d - 1) ≤ σ l ∧ σ l < (j + 1) * 2 ^ (k - d)) ∧
      (∀ b l, ∃ op, (plant b)[σ l]? = some op ∧ (arrayProblem (2 ^ (k - 1)) r).isQuery op) ∧
      (∀ b l, (arrayProblem (2 ^ (k - 1)) r).spec ((plant b).take (σ l + 1)) = b l) := by
  obtain ⟨h2, hfit, hj1⟩ := node_fits k d j hd hj
  set s := j * 2 ^ (k - d) with hs
  set h := 2 ^ (k - d - 1) with hh
  have hhn : h ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set A := (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)).take s with hA
  set Q := List.ofFn (fun l : Fin h => ArrOp.read (r := r) ⟨l, lt_of_lt_of_le l.2 hhn⟩) with hQ
  set Z := (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)).drop (s + 2 * h) with hZ
  set P := fun b : Fin h → Fin (2 ^ r) =>
    List.ofFn (fun l : Fin h => ArrOp.write (⟨l, lt_of_lt_of_le l.2 hhn⟩ : Fin (2 ^ (k - 1))) (b l)) with hP
  have hAl : A.length = s := by rw [hA, List.length_take, arrHard_length]; omega
  have hQl : Q.length = h := by simp [hQ]
  have hZl : Z.length = 2 ^ k - (s + 2 * h) := by rw [hZ, List.length_drop, arrHard_length]
  have hPl : ∀ b, (P b).length = h := by intro b; simp [hP]
  refine ⟨fun b => A ++ (P b ++ (Q ++ Z)), fun l => s + h + l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; simp only; rw [block_len, hAl, hPl, hQl, hZl]; omega
  · intro b b' i hi
    apply block_fix
    · rw [hPl, hPl]
    · rw [hAl, hPl]; exact hi
  · intro l1 l2 he; simp only at he; ext; omega
  · intro l; have := l.2; simp only; rw [hj1]; omega
  · intro b l
    have := l.2
    have e := block_right A Q Z (P b) l (by omega)
    rw [hAl, hPl] at e
    refine ⟨ArrOp.read ⟨l, by omega⟩, ?_, ⟨_, rfl⟩⟩
    simp only
    rw [e, hQ, List.getElem?_ofFn, dif_pos l.2]
  · intro b l
    have hl := l.2
    have e := block_take A Q Z (P b) l (by omega)
    rw [hAl, hPl] at e
    simp only
    rw [e]
    have hQt : Q.take (l + 1) = Q.take l ++ [ArrOp.read ⟨l, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp [hQ]
    have hPs : P b = (P b).take l ++ [ArrOp.write ⟨l, by omega⟩ (b l)] ++ (P b).drop (l + 1) := by
      conv_lhs => rw [← List.take_append_drop (l + 1) (P b)]
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hPl]; omega)]
      simp [hP]
    rw [hQt]
    unfold arrayProblem
    simp only
    rw [← List.append_assoc, ← List.append_assoc, List.getLast?_concat, List.dropLast_concat]
    simp only
    rw [hPs]
    rw [show ∀ (X Y T : List (ArrOp (2 ^ (k - 1)) r)) (w : ArrOp (2 ^ (k - 1)) r),
      A ++ (X ++ [w] ++ Y) ++ T = (A ++ X) ++ [w] ++ (Y ++ T) from
      fun X Y T w => by simp only [List.append_assoc, List.cons_append, List.nil_append]]
    apply arr_last_write
    intro op hop y hy
    subst hy
    rw [List.mem_append] at hop
    rcases hop with hop | hop
    · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hop
      rw [List.getElem_drop] at hie
      simp only [hP, List.getElem_ofFn, ArrOp.write.injEq] at hie
      have := congrArg Fin.val hie.1; simp at this; omega
    · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hop
      rw [List.getElem_take] at hie
      simp [hQ] at hie

theorem array_main_proof {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 2 ≤ k) (D : DS R (ArrOp (2 ^ (k - 1)) r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (arrayProblem (2 ^ (k - 1)) r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4)) :
    ((arrDepths k m r).card : ℝ) * (2 ^ k * r) / (400 * w) ≤
      uexp R (fun ρ => (D.cost ρ (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)) : ℝ)) := by
  apply main_generic D (arrayProblem (2 ^ (k - 1)) r) k m w r hw hCell hAddr hState (by simp)
    hcorr hsec _ (arrHard_length _ _ _ _)
  · intro d hd
    unfold arrDepths at hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨hd.1, hd.2.1, hd.2.2⟩
  · intro d hd j hj
    unfold arrDepths at hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact array_plant r k d j hk hd.1 hj

end OramLB


namespace OramLB
open Finset

theorem arrDepths_card_ge (k m r : ℕ) (hmr : max (16 * m) 1024 ≤ 2 ^ (k - 1) * r) :
    min k (Nat.log 2 (2 ^ (k - 1) * r / max (16 * m) 1024) + 1) ≤ (arrDepths k m r).card := by
  set M := max (16 * m) 1024 with hM
  have hMpos : 0 < M := by rw [hM]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set q := 2 ^ (k - 1) * r / M with hq
  have hq0 : q ≠ 0 := by
    rw [hq]; exact (Nat.div_pos hmr hMpos).ne'
  calc min k (Nat.log 2 q + 1) = (range (min k (Nat.log 2 q + 1))).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro d hd
      rw [mem_range, lt_min_iff] at hd
      unfold arrDepths
      rw [mem_filter, mem_range]
      refine ⟨hd.1, ?_⟩
      have h1 : 2 ^ d ≤ q := Nat.pow_le_of_le_log hq0 (by omega)
      have h2 : q * M ≤ 2 ^ (k - 1) * r := Nat.div_mul_le_self _ _
      have h3 : 2 ^ (k - 1) = 2 ^ d * 2 ^ (k - d - 1) := by rw [← pow_add]; congr 1; omega
      have h4 : 2 ^ d * M ≤ 2 ^ d * (r * 2 ^ (k - d - 1)) := by
        calc 2 ^ d * M ≤ q * M := Nat.mul_le_mul_right _ h1
          _ ≤ 2 ^ (k - 1) * r := h2
          _ = 2 ^ d * (r * 2 ^ (k - d - 1)) := by rw [h3]; ring
      have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
      exact ⟨le_trans (le_max_left _ _) h5, le_trans (le_max_right _ _) h5⟩

theorem array_log_proof {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 2 ≤ k) (D : DS R (ArrOp (2 ^ (k - 1)) r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (arrayProblem (2 ^ (k - 1)) r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4))
    (hmr : max (16 * m) 1024 ≤ 2 ^ (k - 1) * r) :
    ((min k (Nat.log 2 (2 ^ (k - 1) * r / max (16 * m) 1024) + 1) : ℕ) : ℝ) / 400 ≤
      uexp R (fun ρ => (D.cost ρ (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)) : ℝ))
        * w / (2 ^ k * r) := by
  have hmain := array_main_proof k m w r hk D hw hCell hAddr hState hcorr hsec
  have hc := arrDepths_card_ge k m r hmr
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0] at hmr; simp at hmr
    · exact h0
  have hrpos : (0:ℝ) < r := by exact_mod_cast hr
  have hwpos : (0:ℝ) < w := by exact_mod_cast hw
  have hcR : ((min k (Nat.log 2 (2 ^ (k - 1) * r / max (16 * m) 1024) + 1) : ℕ) : ℝ) ≤
      (arrDepths k m r).card := by exact_mod_cast hc
  set E := uexp R (fun ρ => (D.cost ρ (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)) : ℝ))
  have hK : (0:ℝ) < 2 ^ k * r := by positivity
  rw [div_le_div_iff₀ (by norm_num) hK]
  rw [div_le_iff₀ (by positivity)] at hmain
  nlinarith

end OramLB

open OramLB in
theorem solution {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 2 ≤ k) (D : DS R (ArrOp (2 ^ (k - 1)) r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (arrayProblem (2 ^ (k - 1)) r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4))
    (hmr : max (16 * m) 1024 ≤ 2 ^ (k - 1) * r) :
    ((min k (Nat.log 2 (2 ^ (k - 1) * r / max (16 * m) 1024) + 1) : ℕ) : ℝ) / 400 ≤
      uexp R (fun ρ => (D.cost ρ (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)) : ℝ))
        * w / (2 ^ k * r) := by
  exact OramLB.array_log_proof k m w r hk D hw hCell hAddr hState hcorr hsec hmr
