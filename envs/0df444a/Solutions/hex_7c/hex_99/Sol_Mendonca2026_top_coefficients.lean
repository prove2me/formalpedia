-- Prove2me | solution 1 for Mendonca2026.top_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:51:05.433977+00:00
-- url     : https://prove2.me/submissions/f9736b27-8bf5-4e80-b091-cb7e41aa8a00

import Theorems.hex_4a.hex_b4.Thm_Mendonca2026_multiset_recurrence
import Theorems.hex_2a.hex_15.Thm_Mendonca2026_defect_one
import Mathlib

open Mendonca2026 Finset Polynomial

namespace ArityDiff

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

private structure Near (d l : ℕ) (P Q : ℚ[X]) : Prop where
  left : P.natDegree ≤ d
  right : Q.natDegree ≤ d
  gap : P = Q ∨ (P-Q).natDegree + l ≤ d

variable {d e l : ℕ} {P Q U V : ℚ[X]}

private lemma Near.widen (h : Near d l P Q) (he : d ≤ e) : Near e l P Q :=
  ⟨h.left.trans he, h.right.trans he, h.gap.imp_right (·.trans he)⟩

private lemma sum_loss (h : P = 0 ∨ P.natDegree+l ≤ d) (g : Q = 0 ∨ Q.natDegree+l ≤ d) :
    P+Q = 0 ∨ (P+Q).natDegree+l ≤ d := by
  rcases h with rfl|h
  · simpa using g
  rcases g with rfl|g
  · simp [h]
  right
  have := natDegree_add_le P Q
  omega

private lemma Near.add (h : Near d l P Q) (g : Near d l U V) : Near d l (P+U) (Q+V) := by
  refine ⟨natDegree_add_le_of_degree_le h.left g.left, natDegree_add_le_of_degree_le h.right g.right, ?_⟩
  rw [← sub_eq_zero, add_sub_add_comm]
  exact sum_loss (h.gap.imp_left sub_eq_zero.mpr) (g.gap.imp_left sub_eq_zero.mpr)

private lemma Near.mul (h : Near d l P Q) (g : Near e l U V) : Near (d+e) l (P*U) (Q*V) := by
  refine ⟨natDegree_mul_le_of_le h.left g.left,natDegree_mul_le_of_le h.right g.right,?_⟩
  rw [← sub_eq_zero,show P*U-Q*V = (P-Q)*U + Q*(U-V) by ring]
  apply sum_loss
  · rcases h.gap with rfl|hg
    · simp
    right
    have := (natDegree_mul_le (p := P-Q) (q := U)).trans (Nat.add_le_add_left g.left _)
    omega
  · rcases g.gap with rfl|hg
    · simp
    right
    have := (natDegree_mul_le (p := Q) (q := U-V)).trans (Nat.add_le_add_right h.right _)
    omega

private lemma near_prod {ι : Type} (s : Finset ι) (d : ι → ℕ) (P Q : ι → ℚ[X])
    (h : ∀ i ∈ s, Near (d i) l (P i) (Q i)) : Near (∑ i ∈ s, d i) l (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp,Or.inl rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun a ha => h a (mem_insert_of_mem ha)))

private lemma near_sum {ι : Type} (s : Finset ι) (P Q : ι → ℚ[X])
    (h : ∀ i ∈ s, Near d l (P i) (Q i)) : Near d l (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp,Or.inl rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun a ha => h a (mem_insert_of_mem ha)))

private noncomputable def multi (P : ℚ[X]) (m : ℕ) :=
  C (m.factorial : ℚ)⁻¹ * (ascPochhammer ℚ m).comp P

private lemma eval_multi (m a : ℕ) (x : ℚ) (h : P.eval x = a) :
    (multi P m).eval x = Nat.multichoose a m := by
  rw [multi,eval_mul,eval_C,eval_comp,h,← Nat.cast_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose',Nat.multichoose_eq,Nat.cast_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

private lemma near_multi (h : Near d l P Q) (m : ℕ) : Near (d*m) l (multi P m) (multi Q m) := by
  have H : Near (d*m) l ((ascPochhammer ℚ m).comp P) ((ascPochhammer ℚ m).comp Q) := by
    induction m with
    | zero => simp; exact ⟨by simp,by simp,Or.inl rfl⟩
    | succ m ih =>
      simp only [ascPochhammer_succ_right, mul_comp,add_comp,X_comp,natCast_comp,Nat.mul_succ]
      exact ih.mul (h.add ⟨by simp,by simp,Or.inl rfl⟩)
  have HC : Near 0 l (C (m.factorial : ℚ)⁻¹) (C (m.factorial : ℚ)⁻¹) := ⟨by simp,by simp,Or.inl rfl⟩
  simpa only [zero_add,multi] using HC.mul H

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

private lemma step_near (hi : i.val+1 = j) (hq : 2 ≤ q) (hr : q ≤ r)
    (P Q : Fin j → ℚ[X]) (h : ∀ a, Near a.val (q-1) (P a) (Q a)) :
    Near (j-2) (q-1) (∑ m ∈ parts i, term q P m) (∑ m ∈ parts i, term r Q m) := by
  apply near_sum
  intro m hm
  obtain ⟨hw,hzero⟩ := (mem_filter.mp hm).2
  have h2 : 2 ≤ size m := by
    have bound : wt m ≤ i.val * size m := by
      unfold wt size
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      by_cases e : a = i
      · simp [e,hzero]
      · exact Nat.mul_le_mul_right _ (by omega)
    by_contra! hsize
    have := Nat.mul_le_mul_left i.val (show size m ≤ 1 by omega)
    omega
  have mass : (∑ a, a.val * (m a).val) + size m = j := by
    unfold wt at hw
    simp only [add_mul,one_mul,sum_add_distrib] at hw
    exact hw
  have prod := near_prod univ (fun a => a.val*(m a).val) (fun a => multi (P a) (m a).val)
    (fun a => multi (Q a) (m a).val) (fun a _ => near_multi (h a) _)
  unfold term
  by_cases hs : size m ≤ q
  · rw [if_pos hs,if_pos (hs.trans hr)]
    exact prod.widen (by omega)
  rw [if_neg hs]
  split_ifs
  · have H := prod.right
    exact ⟨by simp, by omega, Or.inr (by rw [zero_sub,natDegree_neg]; omega)⟩
  · exact ⟨by simp,by simp,Or.inl rfl⟩

private lemma paired (hq : 2 ≤ q) (hr : q ≤ r) (hj : 1 ≤ j) :
    ∃ P Q : ℚ[X], Near (j-1) (q-1) P Q ∧
      ∀ N : ℕ, j < q^N → (A q N j : ℚ) = P.eval (N : ℚ) ∧ (A r N j : ℚ) = Q.eval (N : ℚ) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj1 : j = 1
    · subst j
      refine ⟨1,1,⟨by simp,by simp,Or.inl rfl⟩,fun N hN => ?_⟩
      have hN' : 1 ≤ N := by by_contra! h; simp [show N = 0 by omega] at hN
      simp [defect_one q N hq hN',defect_one r N (hq.trans hr) hN']
    let i : Fin j := ⟨j-1,by omega⟩
    have hi : i.val+1 = j := by simp [i]; omega
    have aux (a : Fin j) : ∃ P Q : ℚ[X], Near a.val (q-1) P Q ∧
        ∀ N : ℕ, j < q^N → a ≠ i → (P.eval (N : ℚ) = A q N (a.val+1) ∧ Q.eval (N : ℚ) = A r N (a.val+1)) := by
      by_cases ha : a = i
      · exact ⟨0,0,⟨by simp,by simp,Or.inl rfl⟩,fun _ _ e => (e ha).elim⟩
      obtain ⟨P,Q,hpq,hfit⟩ := ih (a.val+1) (by omega) (by omega)
      exact ⟨P,Q,hpq,fun N hN _ => by
        obtain ⟨hp,hq'⟩ := hfit N (by omega)
        exact ⟨hp.symm,hq'.symm⟩⟩
    choose P Q hpq fit using aux
    let F := ∑ m ∈ parts i, term q P m
    let G := ∑ m ∈ parts i, term r Q m
    have close : Near (j-2) (q-1) F G := step_near hi hq hr P Q hpq
    have hf (N : ℕ) (hN : j < q^N) : (A q (N+1) j : ℚ) - A q N j = F.eval (N : ℚ) :=
      step_eval hi hq P N hN (fun a ha => (fit a N hN ha).1)
    have hg (N : ℕ) (hN : j < q^N) : (A r (N+1) j : ℚ) - A r N j = G.eval (N : ℚ) :=
      step_eval hi (hq.trans hr) Q N (hN.trans_le (Nat.pow_le_pow_left hr N)) (fun a ha => (fit a N hN ha).2)
    obtain ⟨B,hB,_,eb⟩ := accumulate q j (j-2) hq (fun n => A r n j) G close.right hg
    have hb : B.natDegree ≤ j-1 := by omega
    let f (N : ℕ) := (A q N j : ℚ) - A r N j
    have hd (N : ℕ) (hN : j < q^N) : f (N+1) - f N = (F-G).eval (N : ℚ) := by
      unfold f; rw [eval_sub]; linarith [hf N hN,hg N hN]
    have diff : ∃ D : ℚ[X], (D = 0 ∨ D.natDegree + (q-1) ≤ j-1) ∧
          ∀ N : ℕ, j < q^N → f N = D.eval (N : ℚ) := by
      by_cases hjq : j ≤ q
      · have E : F = G := close.gap.resolve_right (by omega)
        have fixed (N : ℕ) (hN : j < q^N) : f (N+1) = f N := by
          exact sub_eq_zero.mp (by rw [hd N hN,E,sub_self,eval_zero])
        by_cases heq : j = q
        · refine ⟨C (f 2),Or.inr (by rw [natDegree_C]; omega),fun N hN => ?_⟩
          have hn : 2 ≤ N := by by_contra! h; interval_cases N <;> simp [heq] at hN; omega
          clear hN
          rw [eval_C]
          induction N, hn using Nat.le_induction with
          | base => rfl
          | succ n hn ih => exact (fixed n (lt_of_lt_of_le (show j < q^2 by rw [sq]; nlinarith)
              (Nat.pow_le_pow_right (by omega) hn))).trans ih
        · have base (s : ℕ) (hs : q ≤ s) : A s 1 j = 0 := by
            apply card_eq_zero.mpr
            refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
            have hx' := (mem_filter.mp hx).2
            rw [pow_one] at hx'
            have := Nat.mul_le_mul_left (s-1) (show 2 ≤ j by omega)
            omega
          refine ⟨0,Or.inl rfl,fun N hN => ?_⟩
          have hn : 1 ≤ N := by by_contra! h; simp [show N = 0 by omega] at hN; omega
          clear hN
          rw [eval_zero]
          induction N, hn using Nat.le_induction with
          | base => simp [f,base q le_rfl,base r hr]
          | succ n hn ih => exact (fixed n (lt_of_lt_of_le (show j < q^1 by rw [pow_one]; omega)
              (Nat.pow_le_pow_right (by omega) hn))).trans ih
      · have bound : (F-G).natDegree ≤ j-q-1 := by
          rcases close.gap with h|h
          · simp [h]
          · omega
        obtain ⟨D,hD,_,eD⟩ := accumulate q j (j-q-1) hq f (F-G) bound hd
        exact ⟨D,Or.inr (by omega),eD⟩
    obtain ⟨D,hD,eD⟩ := diff
    have d : D.natDegree ≤ j-1 := by
      rcases hD with rfl|h
      · simp
      · omega
    refine ⟨B+D,B,⟨natDegree_add_le_of_degree_le hb d,hb,?_⟩,fun N hN => ⟨?_,eb N hN⟩⟩
    · rw [add_sub_cancel_left]
      exact hD.imp_left (fun h => by rw [h,add_zero])
    · rw [eval_add,← eD N hN,← eb N hN]; unfold f; ring

end ArityDiff

open ArityDiff

theorem solution (q j : ℕ) (hq : 2 ≤ q) (hqj : q ≤ j) :
    ∃ D : Polynomial ℚ, D.natDegree ≤ j - q ∧
      ∀ N : ℕ, j < q ^ N → (A q N j : ℚ) = (A (j + 1) N j : ℚ) + D.eval (N : ℚ) := by
  obtain ⟨P,Q,h,e⟩ := paired (j := j) (r := j+1) hq (by omega) (by omega)
  refine ⟨P-Q,?_,fun N hN => ?_⟩
  · rcases h.gap with he|he
    · simp [he]
    · omega
  · rw [eval_sub,(e N hN).1,(e N hN).2]; ring
