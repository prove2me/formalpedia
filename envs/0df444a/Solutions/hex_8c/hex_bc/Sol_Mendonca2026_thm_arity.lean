-- Prove2me | solution 1 for Mendonca2026.thm_arity
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:53:17.770239+00:00
-- url     : https://prove2.me/submissions/2be7cbe1-7daa-43fd-b53f-79e1a1e41a84

import Theorems.hex_4a.hex_b4.Thm_Mendonca2026_multiset_recurrence
import Theorems.hex_3b.hex_6f.Thm_Mendonca2026_binary_recurrence
import Theorems.hex_7c.hex_99.Thm_Mendonca2026_top_coefficients
import Theorems.hex_2a.hex_15.Thm_Mendonca2026_defect_one
import Theorems.hex_0d.hex_d7.Thm_Mendonca2026_zigzag_recurrence
import Theorems.hex_21.hex_22.Thm_Mendonca2026_zigzag_values
import Mathlib

open Mendonca2026 Finset Polynomial

namespace Arity

private lemma primitive (d : ℕ) (P : ℚ[X]) (hp : P.natDegree ≤ d) :
    ∃ Q : ℚ[X], Q.natDegree ≤ d+1 ∧ Q.coeff (d+1) = P.coeff d / (d+1 : ℚ) ∧
      ∀ x : ℚ, Q.eval (x+1) - Q.eval x = P.eval x := by
  induction d generalizing P with
  | zero =>
    refine ⟨C (P.coeff 0) * X, (natDegree_C_mul_le _ _).trans (by simp), by simp, ?_⟩
    intro x
    have h : P.eval x = P.coeff 0 := by
      exact (congrArg (eval x) (eq_C_of_natDegree_le_zero hp)).trans eval_C
    rw [h]; simp; ring
  | succ d ih =>
    let a := P.coeff (d+1)
    let V := descPochhammer ℚ (d+1)
    let U := descPochhammer ℚ (d+2)
    have hv : V.natDegree = d+1 := descPochhammer_natDegree _ _
    have hu : U.natDegree = d+2 := descPochhammer_natDegree _ _
    have cv : V.coeff (d+1) = 1 := by rw [← hv]; exact (monic_descPochhammer _ _).leadingCoeff
    have cu : U.coeff (d+2) = 1 := by rw [← hu]; exact (monic_descPochhammer _ _).leadingCoeff
    let T := P - C a * V
    have ht : T.natDegree ≤ d := by
      have H : T.natDegree ≤ d+1 := (natDegree_sub_le _ _).trans
        (max_le hp ((natDegree_C_mul_le _ _).trans hv.le))
      have H' : T.coeff (d+1) = 0 := by simp [T,cv,a]
      exact natDegree_le_pred H H'
    obtain ⟨Q,hq,_,he⟩ := ih T ht
    refine ⟨Q + C (a / ((d+1 : ℕ) + 1 : ℚ)) * U, (natDegree_add_le _ _).trans
      (max_le (by omega) ((natDegree_C_mul_le _ _).trans hu.le)), ?_, ?_⟩
    · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega), coeff_C_mul,cu,zero_add,mul_one]
    · intro x
      have e1 : U.eval (x+1) = (x+1) * V.eval x := by
        unfold U V
        rw [descPochhammer_succ_left, eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one,add_sub_cancel_right]
      have e2 : U.eval x = V.eval x * (x-((d+1 : ℕ) : ℚ)) := descPochhammer_succ_eval _ _
      have e := he x
      simp only [T,eval_sub,eval_mul,eval_C] at e
      rw [eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,e1,e2]
      have hn : ((d+1 : ℕ) : ℚ)+1 ≠ 0 := by positivity
      field_simp
      linear_combination (((d+1 : ℕ) : ℚ)+1) * e

private lemma accumulate (q j d : ℕ) (hq : 2 ≤ q) (f : ℕ → ℚ) (P : ℚ[X])
    (hp : P.natDegree ≤ d) (h : ∀ N : ℕ, j < q^N → f (N+1) - f N = P.eval (N : ℚ)) :
    ∃ Q : ℚ[X], Q.natDegree ≤ d+1 ∧ Q.coeff (d+1) = P.coeff d / (d+1 : ℚ) ∧
      ∀ N : ℕ, j < q^N → f N = Q.eval (N : ℚ) := by
  obtain ⟨Q,hq',hc,he⟩ := primitive d P hp
  have hex : ∃ n : ℕ, j < q^n := ⟨j,Nat.lt_pow_self (by omega)⟩
  let m := Nat.find hex
  refine ⟨Q + C (f m - Q.eval (m : ℚ)), natDegree_add_le_of_degree_le hq' (by rw [natDegree_C]; omega), ?_, ?_⟩
  · simp [coeff_add, hc]
  · intro N hN
    have hm : m ≤ N := Nat.find_min' hex hN
    have hm' : j < q^m := Nat.find_spec hex
    clear hN
    induction N, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hh := h n (hm'.trans_le (Nat.pow_le_pow_right (by omega) hn))
      simp only [eval_add,eval_C,Nat.cast_succ] at ih ⊢
      linarith [he n]

variable {P : ℚ[X]}
private noncomputable def multi (P : ℚ[X]) (m : ℕ) :=
  C (m.factorial : ℚ)⁻¹ * (ascPochhammer ℚ m).comp P

private lemma eval_multi (m a : ℕ) (x : ℚ) (h : P.eval x = a) :
    (multi P m).eval x = Nat.multichoose a m := by
  rw [multi,eval_mul,eval_C,eval_comp,h,← Nat.cast_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose',Nat.multichoose_eq,Nat.cast_mul]
  exact inv_mul_cancel_left₀ (by positivity) _


private abbrev Profile (j : ℕ) := Fin j → Fin (j+1)
private def size {j : ℕ} (m : Profile j) := ∑ a, (m a).val
private def wt {j : ℕ} (m : Profile j) := ∑ a, (a.val+1) * (m a).val
private def parts {j : ℕ} (i : Fin j) := univ.filter (fun m : Profile j => wt m = j ∧ m i = 0)
private noncomputable def term {j : ℕ} (q : ℕ) (P : Fin j → ℚ[X]) (m : Profile j) : ℚ[X] :=
  if size m ≤ q then ∏ a, multi (P a) (m a).val else 0

variable {j q r : ℕ} {i : Fin j}

private lemma step_eval (hi : i.val+1 = j) (hq : 2 ≤ q) (P : Fin j → ℚ[X])
    (N : ℕ) (hN : j < q^N)
    (he : ∀ a : Fin j, a ≠ i → (P a).eval (N : ℚ) = A q N (a.val+1)) :
    (A q (N+1) j : ℚ) - A q N j = (∑ m ∈ parts i, term q P m).eval (N : ℚ) := by
  let m₀ : Profile j := fun a => if a = i then ⟨1,by omega⟩ else 0
  have h₀ : m₀ i ≠ 0 := by simp [m₀,Fin.ext_iff]
  have hw : wt m₀ = j := by
    unfold wt
    rw [sum_eq_single_of_mem i (mem_univ _) (by intro b _ hb; simp [m₀,hb])]
    simp [m₀,hi]
  have hs : size m₀ = 1 := by
    unfold size
    rw [sum_eq_single_of_mem i (mem_univ _) (by intro b _ hb; simp [m₀,hb])]
    simp [m₀]
  have sets : univ.filter (fun m : Profile j => wt m = j ∧ size m ≤ q) =
      insert m₀ ((parts i).filter (fun m => size m ≤ q)) := by
    ext m
    simp only [parts,mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨hm,hq'⟩
      by_cases h : m i = 0
      · exact Or.inr ⟨⟨hm,h⟩,hq'⟩
      left
      have hpos : 1 ≤ (m i).val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
      unfold wt at hm
      rw [← add_sum_erase _ _ (mem_univ i),hi] at hm
      have hle := Nat.le_mul_of_pos_right j hpos
      have hmi : (m i).val = 1 := (Nat.mul_right_inj (show j ≠ 0 by omega)).mp (by rw [mul_one]; omega)
      have hrest : ∑ a ∈ univ.erase i, (a.val+1)*(m a).val = 0 := by omega
      funext a
      by_cases ha : a = i
      · subst a; apply Fin.ext; simp [m₀,hmi]
      · have H := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest a
          (mem_erase.mpr ⟨ha,mem_univ _⟩)
        apply Fin.ext
        simp [m₀,ha]
        exact Fin.ext ((mul_eq_zero.mp H).resolve_left (by omega))
    · rintro (rfl | ⟨⟨hw',_⟩,hs'⟩)
      · exact ⟨hw, hs.le.trans (by omega)⟩
      · exact ⟨hw',hs'⟩
  let f (m : Profile j) := ∏ a, Nat.multichoose (A q N (a.val+1)) (m a).val
  have one : f m₀ = A q N j := by
    unfold f
    rw [prod_eq_single_of_mem i (mem_univ _) (by intro b _ hb; simp [m₀,hb])]
    simp [m₀,hi,Nat.multichoose_one_right]
  have recur : A q (N+1) j = ∑ m ∈ univ.filter (fun m : Profile j => wt m = j ∧ size m ≤ q), f m :=
    multiset_recurrence q N j hq (by omega) hN
  rw [recur,sets,sum_insert (by simp [parts,h₀]),one,Nat.cast_add,add_sub_cancel_left,
      Nat.cast_sum,eval_finsetSum,sum_filter]
  apply sum_congr rfl
  intro m hm
  unfold term
  split_ifs
  · rw [eval_prod,show f m = _ from rfl,Nat.cast_prod]
    apply prod_congr rfl
    intro a _
    by_cases ha : a = i
    · subst a
      have H : m i = 0 := (mem_filter.mp hm).2.2
      simp [H,multi]
    · exact (eval_multi _ _ _ (he a ha)).symm
  · simp

private lemma existence (hq : 2 ≤ q) (hj : 1 ≤ j) :
    ∃ P : ℚ[X], ∀ N : ℕ, j < q^N → (A q N j : ℚ) = P.eval (N : ℚ) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let i : Fin j := ⟨j-1,by omega⟩
    have hi : i.val+1 = j := by simp [i]; omega
    have aux (a : Fin j) : ∃ P : ℚ[X], ∀ N : ℕ, j < q^N → a ≠ i → P.eval (N : ℚ) = A q N (a.val+1) := by
      by_cases ha : a = i
      · exact ⟨0,fun _ _ h => (h ha).elim⟩
      obtain ⟨P,hP⟩ := ih (a.val+1) (by omega) (by omega)
      exact ⟨P,fun N hN _ => (hP N (by omega)).symm⟩
    choose P fit using aux
    let F := ∑ m ∈ parts i, term q P m
    obtain ⟨Q,_,_,he⟩ := accumulate q j F.natDegree hq (fun N => A q N j) F le_rfl
      (fun N hN => step_eval hi hq P N hN (fun a ha => fit a N hN ha))
    exact ⟨Q,he⟩

private lemma large_arity (hq : 2 ≤ q) (hr : 2 ≤ r) (N : ℕ) (hN : 1 ≤ N)
    (hj : 1 ≤ j) (hqj : j < q) (hrj : j < r) : A q N j = A r N j := by
  induction N, hN using Nat.le_induction generalizing j with
  | base =>
    by_cases h : j = 1
    · subst j; rw [defect_one q 1 hq le_rfl,defect_one r 1 hr le_rfl]
    have base (s : ℕ) (hs : j < s) : A s 1 j = 0 := by
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hx' := (mem_filter.mp hx).2
      rw [pow_one] at hx'
      have := Nat.mul_le_mul_left (s-1) (show 2 ≤ j by omega)
      omega
    rw [base q hqj,base r hrj]
  | succ n hn ih =>
    have cutoff (s : ℕ) (hs : j < s) :
        univ.filter (fun m : Profile j => wt m = j ∧ size m ≤ s) = univ.filter (fun m => wt m = j) := by
      ext m
      have h : size m ≤ wt m := sum_le_sum (fun a _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos a.val))
      simp only [mem_filter,mem_univ,true_and]; omega
    have bound (s : ℕ) (hs : j < s) : j < s^n :=
      hs.trans_le ((pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) hn))
    rw [multiset_recurrence q n j hq hj (bound q hqj),multiset_recurrence r n j hr hj (bound r hrj)]
    apply sum_congr ((cutoff q hqj).trans (cutoff r hrj).symm)
    intro m _
    apply prod_congr rfl
    intro a _
    rw [ih (j := a.val+1) (by omega) (by omega) (by omega)]

private lemma integral_tail (f : ℚ → ℚ) (d M : ℕ) (hd : (fwdDiff (1 : ℚ))^[d] f = 0)
    (he : ∀ n : ℤ, M ≤ n → ∃ m : ℤ, f n = m) (n : ℤ) : ∃ m : ℤ, f n = m := by
  induction d generalizing f n with
  | zero =>
    change f = 0 at hd
    exact ⟨0,by simp [hd]⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hd
    have de (z : ℤ) (hz : M ≤ z) : ∃ m : ℤ, fwdDiff 1 f z = m := by
      obtain ⟨a,ha⟩ := he z hz
      obtain ⟨b,hb⟩ := he (z+1) (by omega)
      simp only [Int.cast_add,Int.cast_one] at hb
      exact ⟨b-a,by simp [fwdDiff,ha,hb]⟩
    have diff := ih _ hd de
    have back (k : ℕ) (z : ℤ) (hz : M ≤ z + k) : ∃ m : ℤ, f z = m := by
      induction k generalizing z with
      | zero => exact he z (by omega)
      | succ k h =>
        obtain ⟨a,ha⟩ := h (z+1) (by omega)
        obtain ⟨b,hb⟩ := diff z
        simp only [Int.cast_add,Int.cast_one,fwdDiff] at ha hb
        exact ⟨a-b,by rw [Int.cast_sub]; linarith⟩
    exact back (Int.toNat (M-n)) n (by omega)

private lemma unique_tail (P Q : ℚ[X]) (M : ℕ)
    (h : ∀ N : ℕ, M ≤ N → P.eval (N : ℚ) = Q.eval (N : ℚ)) : P = Q := by
  apply P.eq_of_infinite_eval_eq
  have inj : Function.Injective (fun n : ℕ => ((M+n : ℕ) : ℚ)) := by
    intro a b e; exact Nat.add_left_cancel (Nat.cast_injective (R := ℚ) e)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  exact h _ (by omega)

private lemma diag_choose (a : ℕ) : 2 * ((a+1).choose 2 : ℚ) = (a : ℚ)*a + a := by
  have H := Nat.descFactorial_eq_factorial_mul_choose (a+1) 2
  simp [Nat.descFactorial_succ,Nat.factorial] at H
  have h : 2 * (a+1).choose 2 = a*a+a := by nlinarith
  exact_mod_cast h

private lemma convolution (n N : ℕ) (hN : n+2 < 2^N) :
    2 * ((A 2 (N+1) (n+2) : ℚ) - A 2 N (n+2)) =
      (∑ k ∈ range (n+1), (A 2 N (k+1) : ℚ) * A 2 N (n-k+1)) +
      if 2 ∣ n then (A 2 N (n/2+1) : ℚ) else 0 := by
  let f (k : ℕ) := (A 2 N (k+1) : ℚ) * A 2 N (n-k+1)
  let I := (range (n+1)).filter (fun k => k < n-k)
  let J := (range (n+1)).filter (fun k => n-k < k)
  let K := (range (n+1)).filter (fun k => k = n-k)
  have flip : ∑ k ∈ I, f k = ∑ k ∈ J, f k := by
    refine sum_bij (fun k _ => n-k) ?_ ?_ ?_ ?_
    · intro k hk; simp [I] at hk; simp [J]; omega
    · intro a ha b hb h; simp [I] at ha hb; omega
    · intro k hk; simp [J] at hk; exact ⟨n-k, by simp [I]; omega, by omega⟩
    · intro k hk; simp [I] at hk; unfold f; rw [show n-(n-k)=k by omega, mul_comm]
  have parts : (∑ k ∈ range (n+1), f k) = (∑ k ∈ I, f k) + (∑ k ∈ J, f k) + ∑ k ∈ K, f k := by
    have e : range (n+1) = (I ∪ J) ∪ K := by ext k; simp [I,J,K]; omega
    have h1 : Disjoint I J := by simp [disjoint_left,I,J]; omega
    have h2 : Disjoint (I ∪ J) K := by simp [disjoint_left,I,J,K]; omega
    rw [e,sum_union h2,sum_union h1]
  have low : (∑ a ∈ (range (n+2)).filter (fun a => 1 ≤ a ∧ a < n+2-a),
      (A 2 N a : ℚ) * A 2 N (n+2-a)) = ∑ k ∈ I, f k := by
    symm
    refine sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
    · intro k hk; simp [I] at hk; simp; omega
    · intro a _ b _ e; omega
    · intro k hk; simp at hk; exact ⟨k-1,by simp [I]; omega,by omega⟩
    · intro k hk; simp [I] at hk; unfold f; rw [show n+2-(k+1) = n-k+1 by omega]
  rw [binary_recurrence N (n+2) (by omega) hN, Nat.cast_add,Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_mul,low]
  change _ = (∑ k ∈ range (n+1), f k) + _
  rw [parts,← flip]
  by_cases h : 2 ∣ n
  · have hK : K = {n/2} := by ext k; simp [K]; omega
    rw [if_pos h,if_pos (show 2 ∣ n+2 by omega),hK,sum_singleton,show (n+2)/2=n/2+1 by omega]
    unfold f
    rw [show n-n/2 = n/2 by omega]
    linarith [diag_choose (A 2 N (n/2+1))]
  · have hK : K = ∅ := by ext k; simp [K]; omega
    rw [if_neg h,if_neg (show ¬ 2 ∣ n+2 by omega),hK,sum_empty,Nat.cast_zero]
    ring

private def lambda (k : ℕ) := (zigzag k : ℚ) / k.factorial

private lemma conv_coeff (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ range (n+1), lambda k * lambda (n-k)) = 2 * (n+1 : ℚ) * lambda (n+1) := by
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [mul_sum]
  trans ((∑ k ∈ range (n+1), n.choose k * zigzag k * zigzag (n-k) : ℕ) : ℚ)
  · rw [Nat.cast_sum]
    apply sum_congr rfl
    intro k hk
    have e : (n.choose k : ℚ) * k.factorial * (n-k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k ≤ n from Nat.le_of_lt_succ (mem_range.mp hk))
    rw [← e]
    unfold lambda
    push_cast; field_simp
  · rw [← zigzag_recurrence n hn]
    unfold lambda
    rw [Nat.factorial_succ]
    push_cast; field_simp

private lemma zig_pos (n : ℕ) : 0 < zigzag n := by
  induction n with
  | zero => rw [zigzag_values.1]; decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; rw [zigzag_values.2.1]; decide
    have hh := zigzag_recurrence n (by omega)
    have H := single_le_sum (f := fun k => n.choose k * zigzag k * zigzag (n-k))
      (fun _ _ => Nat.zero_le _) (show 0 ∈ range (n+1) by simp)
    simp [zigzag_values.1] at H
    omega

private lemma binary (n : ℕ) : ∃ P : ℚ[X], P.natDegree ≤ n ∧ P.coeff n = lambda n ∧
    ∀ N : ℕ, n+1 < 2^N → (A 2 N (n+1) : ℚ) = P.eval (N : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨1,by simp,by simp [lambda,zigzag_values.1],fun N hN => ?_⟩
      have hn : 1 ≤ N := by by_contra! h; simp [show N=0 by omega] at hN
      simp [defect_one 2 N le_rfl hn]
    | succ n =>
      have aux (k : ℕ) : ∃ P : ℚ[X], k ≤ n → P.natDegree ≤ k ∧ P.coeff k = lambda k ∧
          ∀ N : ℕ, k+1 < 2^N → (A 2 N (k+1) : ℚ) = P.eval (N : ℚ) := by
        by_cases h : k ≤ n
        · obtain ⟨P,hP⟩ := ih k (by omega)
          exact ⟨P,fun _ => hP⟩
        · exact ⟨0,fun H => (h H).elim⟩
      choose P hP using aux
      let S := ∑ k ∈ range (n+1), P k * P (n-k)
      let T := if 2 ∣ n then P (n/2) else 0
      let F := C (1/2 : ℚ) * (S+T)
      have hs : S.natDegree ≤ n := by
        apply natDegree_sum_le_of_forall_le
        intro k hk
        have h := Nat.le_of_lt_succ (mem_range.mp hk)
        exact (natDegree_mul_le_of_le (hP k h).1 (hP (n-k) (by omega)).1).trans (by omega)
      have ht : T.natDegree ≤ n/2 := by
        unfold T; split_ifs
        · exact (hP _ (by omega)).1
        · simp
      have hf : F.natDegree ≤ n := (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le hs (by omega))
      have coeff : F.coeff n / (n+1 : ℚ) = lambda (n+1) := by
        have h : S.coeff n = ∑ k ∈ range (n+1), lambda k * lambda (n-k) := by
          unfold S; rw [finsetSum_coeff]
          apply sum_congr rfl
          intro k hk
          have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
          have h1 := hP k hk'
          have h2 := hP (n-k) (by omega)
          have e := coeff_mul_add_eq_of_natDegree_le h1.1 h2.1
          rw [Nat.add_sub_of_le hk',h1.2.1,h2.2.1] at e
          exact e
        unfold F
        rw [coeff_C_mul,coeff_add,h]
        by_cases hn : n = 0
        · subst n
          simp [T,(hP 0 le_rfl).2.1,lambda,zigzag_values.1,zigzag_values.2.1]
          norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (show T.natDegree < n by omega),add_zero,conv_coeff n (by omega)]
          field_simp
      have step (N : ℕ) (hN : n+2 < 2^N) :
          (A 2 (N+1) (n+2) : ℚ) - A 2 N (n+2) = F.eval (N : ℚ) := by
        have e : S.eval (N : ℚ) = ∑ k ∈ range (n+1), (A 2 N (k+1) : ℚ) * A 2 N (n-k+1) := by
          unfold S; rw [eval_finsetSum]
          apply sum_congr rfl
          intro k hk
          have hh := mem_range.mp hk
          rw [eval_mul,← (hP k (by omega)).2.2 N (by omega),← (hP (n-k) (by omega)).2.2 N (by omega)]
        have t : T.eval (N : ℚ) = if 2 ∣ n then (A 2 N (n/2+1) : ℚ) else 0 := by
          unfold T; split_ifs
          · exact ((hP _ (by omega)).2.2 N (by omega)).symm
          · exact eval_zero
        unfold F
        rw [eval_mul,eval_C,eval_add,e,t,← convolution n N hN]; ring
      obtain ⟨Q,hq,hc,he⟩ := accumulate 2 (n+2) n le_rfl (fun N => A 2 N (n+2)) F hf step
      exact ⟨Q,hq,hc.trans coeff,he⟩

private lemma transfer (hq : 2 ≤ q) (hj : 2 ≤ j) :
    ∃ D : ℚ[X], D.natDegree ≤ j-2 ∧ ∀ N : ℕ, j < 2^N →
      (A q N j : ℚ) = (A (j+1) N j : ℚ) + D.eval (N : ℚ) := by
  by_cases h : q ≤ j
  · obtain ⟨D,hd,he⟩ := top_coefficients q j hq h
    exact ⟨D,hd.trans (by omega),fun N hN => he N (hN.trans_le (Nat.pow_le_pow_left hq N))⟩
  · refine ⟨0,by simp,fun N hN => ?_⟩
    have hn : 1 ≤ N := by by_contra! h; simp [show N=0 by omega] at hN; omega
    rw [eval_zero, add_zero,large_arity hq (show 2 ≤ j+1 by omega) N hn (by omega) (by omega) (by omega)]

end Arity

open Arity

theorem solution (q j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) :
    ∃ P : Polynomial ℚ, P.natDegree = j - 1 ∧
      P.leadingCoeff = (zigzag (j - 1) : ℚ) / ((j - 1).factorial : ℚ) ∧
      (∀ N : ℕ, j < q ^ N → (A q N j : ℚ) = P.eval (N : ℚ)) ∧
      (∀ n : ℤ, ∃ m : ℤ, P.eval (n : ℚ) = m) := by
  by_cases hj1 : j = 1
  · subst j
    refine ⟨1,by simp,by simp [zigzag_values.1],fun N hN => ?_,fun n => ⟨1,by simp⟩⟩
    have hn : 1 ≤ N := by by_contra! h; simp [show N=0 by omega] at hN
    simp [defect_one q N hq hn]
  have hj' : 2 ≤ j := by omega
  obtain ⟨P,fit⟩ := existence hq hj
  obtain ⟨B,hb,cb,eb⟩ := binary (j-1)
  rw [Nat.sub_add_cancel hj] at eb
  obtain ⟨D,hd,ed⟩ := transfer hq hj'
  obtain ⟨E,he,ee⟩ := transfer le_rfl hj'
  have eq : P = B + (D-E) := by
    apply unique_tail _ _ j
    intro N hn
    have hN : j < 2^N := hn.trans_lt Nat.lt_two_pow_self
    rw [eval_add,eval_sub,← fit N (hN.trans_le (Nat.pow_le_pow_left hq N)),← eb N hN,ed N hN,ee N hN]
    ring
  have hc : P.coeff (j-1) = lambda (j-1) := by
    rw [eq,coeff_add,coeff_sub,coeff_eq_zero_of_natDegree_lt (show D.natDegree < j-1 by omega),
      coeff_eq_zero_of_natDegree_lt (show E.natDegree < j-1 by omega),cb,sub_self,add_zero]
  have deg : P.natDegree = j-1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [eq]
      exact natDegree_add_le_of_degree_le hb ((natDegree_sub_le D E).trans (by omega))
    · rw [hc,lambda]; have := zig_pos (j-1); positivity
  refine ⟨P,deg,by rw [leadingCoeff,deg,hc]; rfl,fit,?_⟩
  apply integral_tail _ _ j P.fwdDiff_iter_degree_add_one_eq_zero
  intro n hn
  lift n to ℕ using (by omega)
  have hN : j < q^n := (show j ≤ n by omega).trans_lt (Nat.lt_pow_self (by omega))
  exact ⟨A q n j,by simpa using (fit n hN).symm⟩
