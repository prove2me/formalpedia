-- Prove2me | solution 1 for DynApproxIdx.Main.errata_divergence_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:55:24.620641+00:00
-- url     : https://prove2.me/submissions/6bff4623-6efa-4388-9133-5e9a583081d4

import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix

private theorem same_head (k x : ℕ) (p s : Word) : reports k (x::p) (x::s)=reports k p s := by
  cases k <;> simp [reports,strip]
private theorem empty_pattern (k : ℕ) (s : Word) : reports k [] s=1 := by cases k <;> simp [reports,strip]
private theorem copies_cons (b : ℕ) (r s : Word) :
    copies (b::r) (b::s) = (copies r s).map (List.cons b) := by
  unfold copies
  simp only [lcp,if_pos rfl,if_true,Nat.add_comm 1,List.take_succ_cons,List.drop_succ_cons]
  cases r.drop (lcp r s) <;> cases s.drop (lcp r s) <;> rfl
private theorem patterns_cons (b : ℕ) (r p : Word) :
    patterns (b::r) (b::p) = (patterns r p).map (List.cons b) := by
  unfold patterns
  simp only [lcp,if_pos rfl,if_true,Nat.add_comm 1,List.take_succ_cons,List.drop_succ_cons]
  cases r.drop (lcp r p) <;> cases p.drop (lcp r p) <;> rfl

private theorem vertical (r p s : Word) (k : ℕ) (before : lcp r s < lcp r p) :
    ((copies r s).map (reports k p)).sum = reports (k+1) p s := by
  induction r generalizing p s with
  | nil => simp [lcp] at before
  | cons b r ih =>
    cases p with
    | nil => simp [lcp] at before
    | cons x ps =>
      by_cases h : b=x
      swap
      · simp [lcp,h] at before
      subst x
      cases s with
      | nil =>
        simp only [copies,lcp,List.take_zero,List.drop_zero,List.nil_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Nat.add_zero,same_head]
        rw [reports];rfl
      | cons a ss =>
        by_cases ba : b=a
        · subst a
          rw [copies_cons,same_head]
          simp only [List.map_map,Function.comp_def,same_head]
          exact ih ps ss (by simpa [lcp] using before)
        · simp only [copies,lcp,if_neg ba,List.take_zero,List.drop_zero,List.nil_append,
            List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,same_head]
          conv_rhs => rw [reports,strip,if_neg ba]
          simp [Nat.add_assoc]

private theorem horizontal (r p s : Word) (k : ℕ) (before : lcp r p < lcp r s) :
    (if lcp r p = p.length then 1 else ((patterns r p).map (fun q => reports k q s)).sum) =
      reports (k+1) p s := by
  induction r generalizing p s with
  | nil => simp [lcp] at before
  | cons b r ih =>
    cases s with
    | nil => simp [lcp] at before
    | cons y ss =>
      by_cases h : b=y
      swap
      · simp [lcp,h] at before
      subst y
      cases p with
      | nil => simp [lcp,empty_pattern]
      | cons a ps =>
        by_cases ba : b=a
        · subst a
          simp only [lcp,if_pos rfl,if_true,List.length_cons,Nat.add_comm 1,Nat.add_right_cancel_iff,
            patterns_cons,List.map_map,Function.comp_def,same_head]
          exact ih ps ss (by simpa [lcp] using before)
        · simp only [lcp,if_neg ba,List.length_cons,Nat.zero_ne_add_one,if_false,patterns,
            List.take_zero,List.drop_zero,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,
            List.sum_nil,Nat.add_zero,same_head]
          conv_rhs => rw [reports,strip,if_neg (Ne.symm ba)]
          simp [Nat.add_assoc]

private theorem tied_now (p s : Word) (k : ℕ) : tied k p s = reports (k+1) p s := by
  cases p with
  | nil => simp [tied,empty_pattern]
  | cons a ps =>
    cases s with
    | nil => rfl
    | cons b ss =>
      by_cases h : a=b
      · subst b; simp [tied,same_head]
      · simp [tied,h,reports,strip]

private theorem common (r p : Word) : (r.take (lcp r p)) = p.take (lcp r p) := by
  induction r generalizing p with
  | nil => simp [lcp]
  | cons x r ih =>
    cases p with
    | nil => simp [lcp]
    | cons y p =>
      by_cases h : x=y
      · subst y;simpa [lcp,Nat.add_comm 1] using ih p
      · simp [lcp,h]

private theorem same_prefix (u p s : Word) (k : ℕ) : reports k (u++p) (u++s) = reports k p s := by
  induction u with
  | nil => rfl
  | cons x u ih => simpa [same_head] using ih

private theorem delegate (r p s : Word) (k : ℕ) : dispatch k r p s=reports (k+1) p s := by
  unfold dispatch
  dsimp only
  split_ifs with h h' e
  · exact vertical _ _ _ _ h
  · simpa only [e,ite_true] using horizontal r p s k h'
  · simpa only [e,ite_false] using horizontal r p s k h'
  · have eq : lcp r p=lcp r s := by omega
    let d := lcp r p
    have same : p.take d = s.take (lcp r s) := (common r p).symm.trans (eq ▸ common r s)
    rw [tied_now]
    have H := same_prefix (p.take d) (p.drop d) (s.drop (lcp r s)) (k+1)
    rw [List.take_append_drop,same,List.take_append_drop] at H
    exact H.symm

theorem solution (r p : Word) (dictionary : List (ℕ × Word)) (k : ℕ) :
    (dictionary.map (fun entry => (entry.1,dispatch k r p entry.2))) =
      dictionary.map (fun entry => (entry.1,reports (k+1) p entry.2)) ∧
    (∀ s, lcp r s < lcp r p →
      ((copies r s).map (reports k p)).sum = reports (k+1) p s) ∧
    (∀ s, lcp r p < lcp r s →
      (if lcp r p = p.length then 1 else ((patterns r p).map (fun q => reports k q s)).sum) =
        reports (k+1) p s) ∧
    (∀ s, (copies r s).length ≤ 3) ∧ (patterns r p).length ≤ 3 := by
  refine ⟨by simp only [delegate],fun s => vertical r p s k,fun s => horizontal r p s k,?_,?_⟩
  · intro s
    cases er : r.drop (lcp r s) <;> cases es : s.drop (lcp r s) <;> simp [copies,er,es]
  · cases er : r.drop (lcp r p) <;> cases ep : p.drop (lcp r p) <;> simp [patterns,er,ep]
