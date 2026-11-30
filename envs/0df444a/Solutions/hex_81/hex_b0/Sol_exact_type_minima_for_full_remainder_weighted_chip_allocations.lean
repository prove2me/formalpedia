-- Prove2me | solution 1 for exact_type_minima_for_full_remainder_weighted_chip_allocations
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:34:22.874887+00:00
-- url     : https://prove2.me/submissions/69f1a4cf-39e7-4df5-bab8-8d20fd5e44c8

import Definitions.hex_0f.hex_37.Def_B66P0701
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace ChipRemainder

variable {T E : Type} [Fintype T] [Fintype E] {m : ℕ}

noncomputable def Allocation.reindex {T' E' : Type} [Fintype T'] [Fintype E']
    (A : Allocation T E m) (a : T' ≃ T) (b : E' ≃ E) : Allocation T' E' m where
  weight := A.weight ∘ a
  center := A.center ∘ a
  outside := fun t e => A.outside (a t) (b e)
  positive := fun t => A.positive (a t)
  quota := fun t => by rw [b.sum_comp]; exact A.quota (a t)
  center_load := by exact a.sum_comp (fun t => (A.center t:ℝ)*A.weight t) |>.trans A.center_load
  outside_load := fun e => (a.sum_comp (fun t => (A.outside t (b e):ℝ)*A.weight t)).trans (A.outside_load (b e))

private theorem center_weight_le (A : Allocation T E m) (t : T) :
    (A.center t:ℝ)*A.weight t ≤ 1 := by
  rw [←A.center_load]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (A.positive i).le) (Finset.mem_univ t)

private theorem center_empty_for_full (A : Allocation T E m) (t : T) (ht : A.weight t=2) :
    A.center t=0 := by
  have w := center_weight_le A t
  rw [ht] at w
  have w' : (A.center t:ℝ) < 1 := by linarith
  exact Nat.lt_one_iff.mp (by exact_mod_cast w')

private theorem all_center_nonempty (A : Allocation T E m) : 1 ≤ ∑ t, A.center t := by
  by_contra! h
  have Z : (∑ t,A.center t)=0 := by omega
  have H (t : T) : A.center t = 0 := by
    have U := Finset.single_le_sum (f:=A.center) (fun x _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  simpa [H] using A.center_load

private theorem outside_count_ge (A : Allocation T E m) (hn : ∀ t, A.weight t ≠ 2) (e : E) :
    2 ≤ ∑ t, A.outside t e := by
  classical
  by_contra! h
  obtain ⟨u,hu⟩ : ∃ u, 0 < A.outside u e := by
    by_contra! H
    have Z (t : T) : A.outside t e=0 := Nat.eq_zero_of_le_zero (H t)
    simpa [Z] using A.outside_load e
  have u_le := Finset.single_le_sum (f:=fun t => A.outside t e) (fun x _=>Nat.zero_le _) (Finset.mem_univ u)
  have u1 : A.outside u e=1 := by omega
  have rem := Finset.sum_erase_add (Finset.univ : Finset T) (fun t=>A.outside t e) (Finset.mem_univ u)
  have others (t : T) (ht : t≠u) : A.outside t e=0 := by
    have L := Finset.single_le_sum (s:=Finset.univ.erase u) (f:=fun t=>A.outside t e)
      (fun x _=>Nat.zero_le _) (Finset.mem_erase.2 ⟨ht,Finset.mem_univ _⟩)
    omega
  have Z := Finset.sum_erase_add (Finset.univ : Finset T) (fun t=>(A.outside t e:ℝ)*A.weight t) (Finset.mem_univ u)
  have Z1 : (∑ t∈(Finset.univ : Finset T).erase u,(A.outside t e:ℝ)*A.weight t)=0 :=
    Finset.sum_eq_zero fun t h => by rw [others t (Finset.mem_erase.1 h).1]; simp
  rw [Z1,A.outside_load e,u1] at Z
  apply hn u
  simpa using Z

theorem total_chips (A : Allocation T E m) :
    m * Fintype.card T = (∑ t, A.center t) + ∑ e, ∑ t, A.outside t e := by
  calc
    _ = ∑ _t : T, m := by simp [Nat.mul_comm]
    _ = ∑ t, (A.center t + ∑ e,A.outside t e) :=
      Finset.sum_congr rfl fun t _ => (A.quota t).symm
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=(Finset.univ : Finset T)) (t:=(Finset.univ : Finset E))]

theorem total_weight (A : Allocation T E m) :
    (m:ℝ)*(∑ t,A.weight t)=1+2*(Fintype.card E:ℝ) := by
  have H (t : T) : (m:ℝ)*A.weight t = (A.center t:ℝ)*A.weight t +
      ∑ e,(A.outside t e:ℝ)*A.weight t := by
    have C := congrArg (fun n : ℕ=> (n:ℝ)) (A.quota t)
    push_cast at C
    rw [←C, add_mul,Finset.sum_mul]
  calc
    _ = ∑ t, (m:ℝ)*A.weight t := Finset.mul_sum _ _ _
    _ = _ := by
      simp_rw [H]
      rw [Finset.sum_add_distrib,A.center_load,Finset.sum_comm]
      simp only [A.outside_load,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

theorem no_full_count_bound (A : Allocation T E m) (hn : ∀ t, A.weight t≠2) :
    2*Fintype.card E+1 ≤ m*Fintype.card T := by
  have H : 2*Fintype.card E ≤ ∑ e,∑ t,A.outside t e := by
    have B := Finset.sum_le_sum (s:= (Finset.univ : Finset E)) (f:=fun _=>(2:ℕ))
      (g:=fun e=> ∑ t, A.outside t e) (fun e _=>outside_count_ge A hn e)
    simpa [Nat.mul_comm] using B
  have C := all_center_nonempty A
  rw [total_chips A]
  omega

/-- A weight-two type occupies `m` private singleton tracks and no center.
Relabeling the surviving types and tracks deletes only that full block. -/
theorem remove_full_type (A : Allocation T E m) (u : T) (hu : A.weight u=2) :
    ∃ t e : ℕ, t+1=Fintype.card T ∧ e+m=Fintype.card E ∧
      Nonempty (Allocation (Fin t) (Fin e) m) := by
  classical
  let R : Finset E := Finset.univ.filter fun e => 0<A.outside u e
  let V : Finset T := Finset.univ.erase u
  let W : Finset E := Finset.univ \ R
  have H (e : E) (h : e ∈ R) : A.outside u e = 1 ∧ ∀ t≠u, A.outside t e=0 :=
    weight_two_track_alone A.weight A.outside e u hu A.positive (Finset.mem_filter.1 h).2 (A.outside_load e)
  have Z (e : E) (h : e ∈ W) : A.outside u e=0 := by
    have ne := (Finset.mem_sdiff.1 h).2
    by_contra nz
    exact ne (Finset.mem_filter.2 ⟨Finset.mem_univ _,Nat.pos_of_ne_zero nz⟩)
  have card_R : R.card=m := by
    have A1 := A.quota u
    rw [center_empty_for_full A u hu,zero_add] at A1
    have S : (∑ e ∈ R, A.outside u e)=∑ e, A.outside u e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ ne
      exact Z e (Finset.mem_sdiff.2 ⟨Finset.mem_univ _,ne⟩)
    rw [←S] at A1
    simp only [show (∑ e∈R,A.outside u e) = ∑ _e∈R,1 from Finset.sum_congr rfl (fun e h=>(H e h).1),
      Finset.sum_const,nsmul_eq_mul,mul_one] at A1
    exact A1
  have ac : V.card+1=Fintype.card T := by simpa [V] using Finset.card_erase_add_one (Finset.mem_univ u)
  have bc : W.card+m=Fintype.card E := by
    simpa [W,card_R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  let A' : Allocation {t // t∈V} {e // e∈W} m := {
    weight := fun t=>A.weight t.val
    center := fun t=>A.center t.val
    outside := fun t e=>A.outside t.val e.val
    positive := fun t=>A.positive t.val
    quota := fun t=>by
      rw [←Finset.sum_subtype W (fun _=>Iff.rfl)]
      have S : (∑ e∈W,A.outside t.val e)=∑ e,A.outside t.val e := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ ne
        have er : e∈R := by by_contra z; exact ne (Finset.mem_sdiff.2 ⟨Finset.mem_univ _,z⟩)
        exact (H e er).2 t.val (Finset.mem_erase.1 t.property).1
      rw [S]
      exact A.quota t.val
    center_load := by
      rw [←Finset.sum_subtype V (fun _=>Iff.rfl) (fun t:T=>(A.center t:ℝ)*A.weight t)]
      simpa [V,center_empty_for_full A u hu,A.center_load] using
        Finset.sum_erase_add (Finset.univ : Finset T) (fun t=>(A.center t:ℝ)*A.weight t) (Finset.mem_univ u)
    outside_load := fun e=>by
      rw [←Finset.sum_subtype V (fun _=>Iff.rfl) (fun t:T=>(A.outside t e.val:ℝ)*A.weight t)]
      simpa [V,Z e.val e.property,A.outside_load] using
        Finset.sum_erase_add (Finset.univ : Finset T) (fun t=>(A.outside t e.val:ℝ)*A.weight t) (Finset.mem_univ u) }
  let a : {t // t∈V} ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  let b : {e // e∈W} ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  exact ⟨V.card,W.card,ac,bc,⟨A'.reindex a.symm b.symm⟩⟩

private theorem no_two_remainder (m : ℕ) (m4 : 4 ≤ m)
    (A : Allocation (Fin 2) (Fin (m-1)) m) (hn : ∀ t, A.weight t≠2) : False := by
  let a := A.weight 0
  let b := A.weight 1
  let c := A.center 0
  let d := A.center 1
  have ap : 0<a := A.positive 0
  have bp : 0<b := A.positive 1
  have C : (c:ℝ)*a+(d:ℝ)*b=1 := by simpa [Fin.sum_univ_two,a,b,c,d] using A.center_load
  have O (e : Fin (m-1)) :
      (A.outside 0 e:ℝ)*a+(A.outside 1 e:ℝ)*b=2 := by
    simpa [Fin.sum_univ_two,a,b] using A.outside_load e
  have L (e : Fin (m-1)) : 2≤A.outside 0 e+A.outside 1 e := by
    simpa [Fin.sum_univ_two] using outside_count_ge A hn e
  have R : (m:ℝ)*(a+b)=2*(m:ℝ)-1 := by
    have H := total_weight A
    simp only [Fin.sum_univ_two,Fintype.card_fin] at H
    rw [Nat.cast_sub (by omega : 1≤m)] at H
    dsimp only [a,b]
    norm_num at H
    linarith only [H]
  have M : (4:ℝ)≤m := by exact_mod_cast m4
  have mp : (0:ℝ)<m := by linarith
  have P : 5/3<a+b := by
    by_contra! h
    have B := mul_le_mul_of_nonneg_left h mp.le
    linarith only [R,B,M]
  have Q : a+b<2 := by
    by_contra! h
    have B := mul_le_mul_of_nonneg_left h mp.le
    linarith only [R,B]
  have U : (2*m:ℕ)=c+d+∑ e : Fin (m-1),(A.outside 0 e+A.outside 1 e) := by
    simpa [Fin.sum_univ_two,c,d,Nat.mul_comm] using total_chips A
  have U1 : 1≤c+d := by simpa [Fin.sum_univ_two,c,d] using all_center_nonempty A
  have O0 (u : ℕ) (n : Fin (m-1) → ℕ) (low : ∀ e,u≤n e) :
      (m-1)*u≤∑ e,n e := by
    simpa using Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (m-1))))
      (f:=fun _=>u) (g:=n) (fun e _=>low e)
  have U2 : c+d≤2 := by
    have H := O0 2 _ L
    omega
  by_cases one : c+d=1
  · have X : 2/3<a ∧ 2/3<b := by
      by_cases q : c=1
      · have h : d=0 := by omega
        rw [q,h] at C
        norm_num at C
        constructor <;> linarith only [C,P]
      · have h : c=0 ∧ d=1 := by omega
        rw [h.1,h.2] at C
        norm_num at C
        constructor <;> linarith only [C,P]
    obtain ⟨e,E⟩ : ∃ e : Fin (m-1),3≤A.outside 0 e+A.outside 1 e := by
      by_contra! H
      have S : (∑ e : Fin (m-1),(A.outside 0 e+A.outside 1 e)) ≤ (m-1)*2 := by
        simpa using Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (m-1))))
          (f:=fun e=>A.outside 0 e+A.outside 1 e) (g:=fun _=>2) (fun e _=>by have := H e; omega)
      omega
    have N : (3:ℝ)≤(A.outside 0 e:ℝ)+(A.outside 1 e:ℝ) := by exact_mod_cast E
    have O' := O e
    have E1 : (0:ℝ)≤A.outside 1 e := Nat.cast_nonneg _
    by_cases z : A.outside 0 e=0
    · have E' : 3≤A.outside 1 e := by omega
      have pos : (0:ℝ)<A.outside 1 e := by exact_mod_cast (show 0<A.outside 1 e by omega)
      have N' : (3:ℝ)≤(A.outside 1 e:ℝ) := by exact_mod_cast E'
      have B := mul_lt_mul_of_pos_left X.2 pos
      simp [z] at O'
      linarith only [O',N',B]
    · have pos : (0:ℝ)<A.outside 0 e := by exact_mod_cast Nat.pos_of_ne_zero z
      have A0 := mul_lt_mul_of_pos_left X.1 pos
      have B := mul_le_mul_of_nonneg_left X.2.le E1
      linarith only [O e,N,A0,B]
  · have Two : c+d=2 := by omega
    have Ne : a≠1 ∧ b≠1 := by
      have cases : (c=2 ∧ d=0) ∨ (c=1 ∧ d=1) ∨ (c=0 ∧ d=2) := by omega
      rcases cases with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;>
        rw [r,s] at C <;> norm_num at C <;>
        constructor <;> intro eq <;> linarith only [C,eq,P]
    let i : Fin (m-1) := ⟨0,by omega⟩
    have Two' : A.outside 0 i+A.outside 1 i=2 := by
      have S : (∑ e : Fin (m-1), (A.outside 0 e+A.outside 1 e))=(m-1)*2 := by omega
      by_contra neq
      have P := Finset.sum_lt_sum (s:=(Finset.univ : Finset (Fin (m-1)))) (f:=fun _=>2)
        (g:=fun e=>A.outside 0 e+A.outside 1 e) (fun e _=>L e)
        ⟨i, Finset.mem_univ _,by have := L i; omega⟩
      simpa [S] using P
    have H : (A.outside 0 i=2 ∧ A.outside 1 i=0) ∨
        (A.outside 0 i=1 ∧ A.outside 1 i=1) ∨ (A.outside 0 i=0 ∧ A.outside 1 i=2) := by omega
    have Oi := O i
    rcases H with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · rw [r,s] at Oi
      norm_num at Oi
      exact Ne.1 (by linarith only [Oi])
    · rw [r,s] at Oi
      norm_num at Oi
      linarith only [Oi,Q]
    · rw [r,s] at Oi
      norm_num at Oi
      exact Ne.2 (by linarith only [Oi])

/-- Full remainder `m-1` requires at least `q+3` types for any `m≥4`. -/
theorem remainder_lower (m q t : ℕ) (m4 : 4≤m)
    (A : Allocation (Fin t) (Fin (m*q+(m-1))) m) : q+3≤t := by
  induction q generalizing t with
  | zero =>
    by_contra! h
    have hn (u : Fin t) : A.weight u≠2 := by
      intro hu
      obtain ⟨l,e,_,he,_⟩ := remove_full_type A u hu
      simp at he
      omega
    have H := no_full_count_bound A hn
    simp at H
    have E : t=2 := by
      have C : t=0 ∨ t=1 ∨ t=2 := by omega
      rcases C with rfl|rfl|rfl
      · simp at H
      · simp at H; omega
      · rfl
    subst t
    let A' : Allocation (Fin 2) (Fin (m-1)) m := A.reindex (Equiv.refl _) (finCongr (by simp))
    exact no_two_remainder m m4 A' hn
  | succ q ih =>
    by_contra! h
    by_cases existsFull : ∃ u, A.weight u=2
    · obtain ⟨u,hu⟩ := existsFull
      obtain ⟨l,e,hl,he,⟨B⟩⟩ := remove_full_type A u hu
      simp only [Fintype.card_fin,Nat.mul_succ] at hl he
      have e' : m*q+(m-1)=e := by omega
      let B' := B.reindex (Equiv.refl _) (finCongr e')
      have K := ih l B'
      omega
    · have hn (u : Fin t) := fun h => existsFull ⟨u,h⟩
      have D := no_full_count_bound A hn
      simp only [Fintype.card_fin] at D
      have U := Nat.mul_le_mul_left m (show t≤q+1+2 by omega)
      rw [Nat.mul_add,Nat.mul_two] at U
      have qpos : m≤m*(q+1) := by simpa using Nat.mul_le_mul_left m (show 1≤q+1 by omega)
      omega

/-- Adjoin `q` private full blocks without changing the core's quotas. -/
noncomputable def Allocation.prepend (q : ℕ) (A : Allocation T E m) :
    Allocation (Fin q ⊕ T) ((Fin q × Fin m) ⊕ E) m where
  weight := Sum.elim (fun _=>2) A.weight
  center := Sum.elim (fun _=>0) A.center
  outside := fun t e => match t,e with
    | .inl i,.inl j => if i=j.1 then 1 else 0
    | .inr i,.inr j => A.outside i j
    | _,_ => 0
  positive := by intro i; cases i <;> simp [A.positive]
  quota := by
    intro i
    cases i with
    | inl i =>
      simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Finset.sum_const_zero,
        add_zero,zero_add]
      have H (j : Fin q) : (∑ _k : Fin m, if i=j then 1 else (0:ℕ)) = if i=j then m else 0 := by
        split <;> simp_all
      simp_rw [H]
      simp [eq_comm]
    | inr i => simpa [Fintype.sum_sum_type,Fintype.sum_prod_type] using A.quota i
  center_load := by simpa [Fintype.sum_sum_type] using A.center_load
  outside_load := by
    intro e
    cases e with
    | inl e => simp [Fintype.sum_sum_type,apply_ite,Finset.sum_ite_eq',eq_comm]
    | inr e => simpa [Fintype.sum_sum_type] using A.outside_load e

private noncomputable def embed_core {m t : ℕ} (q : ℕ) (A : Allocation (Fin t) (Fin (m-1)) m) :
    Allocation (Fin (q+t)) (Fin (m*q+(m-1))) m := by
  let B := A.prepend q
  have C : Fintype.card (Fin q ⊕ Fin t)=q+t := by simp
  have D : Fintype.card ((Fin q × Fin m) ⊕ Fin (m-1))=m*q+(m-1) := by simp [Nat.mul_comm]
  exact B.reindex (Fintype.equivFinOfCardEq C).symm (Fintype.equivFinOfCardEq D).symm

private noncomputable def coreFive : Allocation (Fin 3) (Fin 4) 5 where
  weight := ![1,2/5,2/5]
  center := ![1,0,0]
  outside := ![![2,2,0,0],![0,0,5,0],![0,0,0,5]]
  positive := by intro i; fin_cases i <;> norm_num
  quota := by intro i; fin_cases i <;> decide
  center_load := by norm_num [Fin.sum_univ_succ]
  outside_load := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]

private noncomputable def coreSeven : Allocation (Fin 3) (Fin 6) 7 where
  weight := ![1,2/7,4/7]
  center := ![1,0,0]
  outside := ![![2,2,2,0,0,0],![0,0,0,3,3,1],![0,0,0,2,2,3]]
  positive := by intro i; fin_cases i <;> norm_num
  quota := by intro i; fin_cases i <;> decide
  center_load := by norm_num [Fin.sum_univ_succ]
  outside_load := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]

private noncomputable def coreEleven : Allocation (Fin 3) (Fin 10) 11 where
  weight := ![1,4/11,6/11]
  center := ![1,0,0]
  outside := ![![2,2,2,2,2,0,0,0,0,0],![0,0,0,0,0,1,1,1,4,4],![0,0,0,0,0,3,3,3,1,1]]
  positive := by intro i; fin_cases i <;> norm_num
  quota := by intro i; fin_cases i <;> decide
  center_load := by norm_num [Fin.sum_univ_succ]
  outside_load := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]

private noncomputable def coreThirteen : Allocation (Fin 4) (Fin 12) 13 where
  weight := ![1,3/13,4/13,5/13]
  center := ![1,0,0,0]
  outside := ![![1,1,1,1,1,1,1,1,1,1,1,1],
    ![3,3,3,1,1,1,1,0,0,0,0,0],![1,1,1,0,0,0,0,2,2,2,2,2],
    ![0,0,0,2,2,2,2,1,1,1,1,1]]
  positive := by intro i; fin_cases i <;> norm_num
  quota := by intro i; fin_cases i <;> decide
  center_load := by norm_num [Fin.sum_univ_succ]
  outside_load := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]

theorem remainder_five (q : ℕ) :
    Nonempty (Allocation (Fin (q+3)) (Fin (5*q+4)) 5) := ⟨embed_core q coreFive⟩
theorem remainder_seven (q : ℕ) :
    Nonempty (Allocation (Fin (q+3)) (Fin (7*q+6)) 7) := ⟨embed_core q coreSeven⟩
theorem remainder_eleven (q : ℕ) :
    Nonempty (Allocation (Fin (q+3)) (Fin (11*q+10)) 11) := ⟨embed_core q coreEleven⟩
theorem remainder_thirteen_upper (q : ℕ) :
    Nonempty (Allocation (Fin (q+4)) (Fin (13*q+12)) 13) := ⟨embed_core q coreThirteen⟩

/-- At most `q+3` types for the thirteen-chip model would give one of two
finite cores after stripping private singleton blocks. -/
theorem thirteen_small_core (q t : ℕ) (h : t≤q+3)
    (A : Allocation (Fin t) (Fin (13*q+12)) 13) :
    (∃ B : Allocation (Fin 3) (Fin 12) 13, ∀ u, B.weight u ≠ 2) ∨
    (∃ B : Allocation (Fin 4) (Fin 25) 13, ∀ u, B.weight u ≠ 2) := by
  induction q generalizing t with
  | zero =>
    have L := remainder_lower 13 0 t (by decide) A
    have ht : t=3 := by omega
    subst t
    left
    refine ⟨A,?_⟩
    intro u H
    obtain ⟨i,j,_,hj,_⟩ := remove_full_type A u H
    simp at hj
  | succ q ih =>
    by_cases full : ∃ u,A.weight u=2
    · obtain ⟨u,hu⟩ := full
      obtain ⟨i,j,hi,hj,⟨B⟩⟩ := remove_full_type A u hu
      simp only [Fintype.card_fin] at hi hj
      have ej : 13*q+12=j := by omega
      exact ih i (by omega) (B.reindex (Equiv.refl _) (finCongr ej))
    · have nf (u : Fin t) : A.weight u ≠ 2 := fun K => full ⟨u,K⟩
      have L := no_full_count_bound A nf
      simp only [Fintype.card_fin] at L
      have eq : q=0 := by omega
      subst q
      have ht : t=4 := by omega
      subst t
      exact .inr ⟨A,nf⟩

private noncomputable def chipCount (w : T→ℝ) (a : ℝ) (n : T→ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.univ.filter (fun t => w t=a), n t

/-- A two-chip outside track contributes equally to complementary weight
classes, including the case of two chips from one type. -/
private theorem double_track_balance (A : Allocation T E m) (e : E) (a : ℝ)
    (two : (∑ t, A.outside t e)=2) :
    chipCount A.weight a (fun t=>A.outside t e) =
      chipCount A.weight (2-a) (fun t=>A.outside t e) := by
  classical
  let C := Σ t : T, Fin (A.outside t e)
  have con : Fintype.card C = 2 := by
    simpa only [C,Fintype.card_sigma,Fintype.card_fin] using two
  let f := (Fintype.equivFinOfCardEq con).symm
  let W (i : Fin 2) : ℝ := A.weight (f i).1
  have hW : W 0 + W 1=2 := by
    rw [←Fin.sum_univ_two]
    change (∑ i : Fin 2, A.weight (f i).1) = 2
    rw [f.sum_comp (fun x : C => A.weight x.1)]
    rw [Fintype.sum_sigma' (fun t (_ : Fin (A.outside t e)) => A.weight t)]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using A.outside_load e
  have step (r : ℝ) : (∑ i : Fin 2, if W i=r then 1 else (0:ℕ)) =
      chipCount A.weight r (fun t => A.outside t e) := by
    calc
      (∑ i : Fin 2, if W i=r then 1 else (0:ℕ)) = ∑ z : C, if A.weight z.1=r then 1 else 0 :=
        f.sum_comp (fun z : C => if A.weight z.1=r then 1 else (0:ℕ))
      _ = ∑ t : T, ∑ _k : Fin (A.outside t e), if A.weight t=r then 1 else 0 :=
        Fintype.sum_sigma' (fun t (_ : Fin (A.outside t e)) => if A.weight t=r then 1 else (0:ℕ))
      _ = ∑ t, if A.weight t=r then A.outside t e else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : A.weight t=r <;> simp [h]
      _ = _ := (Finset.sum_filter (fun t => A.weight t=r) (fun t => A.outside t e)).symm
  rw [←step a,←step (2-a),Fin.sum_univ_two,Fin.sum_univ_two]
  have H0 : W 0=a ↔ W 1=2-a := by constructor <;> intro h <;> linarith only [h,hW]
  have H1 : W 1=a ↔ W 0=2-a := by constructor <;> intro h <;> linarith only [h,hW]
  rw [if_congr H0 rfl rfl,if_congr H1 rfl rfl]
  exact Nat.add_comm _ _

/-- After the full blocks have been stripped, four types cannot fill 25
outside tracks with thirteen chips each. At least 24 tracks have two chips.
Each complementary weight class balances on those tracks, and at most four
chips remain, too few to change the class difference by thirteen. -/
theorem thirteen_no_four_core (A : Allocation (Fin 4) (Fin 25) 13)
    (hn : ∀ u, A.weight u ≠ 2) : False := by
  classical
  let n (e : Fin 25) := ∑ u,A.outside u e
  let P := Finset.univ.filter fun e : Fin 25 => n e=2
  let Q := Finset.univ \ P
  let center := ∑ u, A.center u
  have two (e : Fin 25) : 2 ≤ n e := outside_count_ge A hn e
  have pc : (∑ e∈P,n e)=2*P.card := by
    trans ∑ _e∈P,(2:ℕ)
    · exact Finset.sum_congr rfl fun e he => (Finset.mem_filter.1 he).2
    · simp [Nat.mul_comm]
  have qc : 3*Q.card ≤ ∑ e∈Q,n e := by
    have h (e : Fin 25) (he : e∈Q) : 3≤n e := by
      have H := two e
      have N : n e≠2 := fun K =>
        (Finset.mem_sdiff.1 he).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,K⟩)
      omega
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Q) (f:=fun _ => 3) (g:=n) h
  have cards : Q.card+P.card=25 := by
    simpa only [Q,Finset.card_univ,Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
  have count : 52=center+∑ e,n e := by
    simpa only [center,n,Fintype.card_fin] using total_chips A
  have part := Finset.sum_sdiff (f:=n) (Finset.subset_univ P)
  change (∑ e∈Q,n e)+(∑ e∈P,n e)=∑ e,n e at part
  rw [←part,pc] at count
  have cmin : 1≤center := all_center_nonempty A
  have rest : center + (∑ e∈Q,n e)≤4 := by omega
  let U (a : ℝ) := Finset.univ.filter (fun t : Fin 4 => A.weight t=a)
  have budget (a : ℝ) : 13*(U a).card =
      (chipCount A.weight a A.center) +
        (∑ e∈Q, chipCount A.weight a (fun t=>A.outside t e)) +
        ∑ e∈P, chipCount A.weight a (fun t=>A.outside t e) := by
    unfold chipCount
    have H : (∑ t∈U a, (A.center t + ∑ e, A.outside t e)) = ∑ _t∈U a, (13:ℕ) :=
      Finset.sum_congr rfl fun t _ => A.quota t
    rw [Finset.sum_add_distrib,Finset.sum_comm] at H
    have Split := Finset.sum_sdiff (f:=fun e : Fin 25 => ∑ t∈U a,A.outside t e) (Finset.subset_univ P)
    change (∑ e∈Q,∑ t∈U a,A.outside t e)+(∑ e∈P,∑ t∈U a,A.outside t e) = _ at Split
    change (∑ t∈U a,A.center t) + (∑ e,∑ t∈U a,A.outside t e) = _ at H
    rw [←Split] at H
    have Uc : (∑ _t∈U a,(13:ℕ))=13*(U a).card := by simp [Nat.mul_comm]
    rw [Uc,←Nat.add_assoc] at H
    exact H.symm
  have rem (a : ℝ) : (chipCount A.weight a A.center) +
      (∑ e∈Q, chipCount A.weight a (fun t=>A.outside t e)) ≤ 4 := by
    have C : chipCount A.weight a A.center ≤ center :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=> Nat.zero_le _)
    have Z : (∑ e∈Q, chipCount A.weight a (fun t=>A.outside t e)) ≤ ∑ e∈Q,n e :=
      Finset.sum_le_sum fun e _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=> Nat.zero_le _)
    omega
  have balanced (a : ℝ) : (U a).card=(U (2-a)).card := by
    have E : (∑ e∈P, chipCount A.weight a (fun t=>A.outside t e)) =
        ∑ e∈P, chipCount A.weight (2-a) (fun t=>A.outside t e) :=
      Finset.sum_congr rfl fun e h => double_track_balance A e a (Finset.mem_filter.1 h).2
    have A1 := budget a
    have A2 := budget (2-a)
    have L := rem a
    have R := rem (2-a)
    omega
  let V : Finset ℝ := Finset.univ.image A.weight ∪ Finset.univ.image (fun t => 2-A.weight t)
  have eq : (∑ t,A.weight t) = ∑ t, (2-A.weight t) := by
    have u1 (t : Fin 4) (_ : t∈Finset.univ) : A.weight t∈V :=
      Finset.mem_union.2 (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have u2 (t : Fin 4) (_ : t∈Finset.univ) : 2-A.weight t∈V :=
      Finset.mem_union.2 (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [←Finset.sum_fiberwise_of_maps_to u1 A.weight,←Finset.sum_fiberwise_of_maps_to u2 (fun t=>2-A.weight t)]
    apply Finset.sum_congr rfl
    intro r _
    have h : (Finset.univ.filter (fun t : Fin 4 => 2-A.weight t=r)) = U (2-r) := by
      ext t
      simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor <;> intro h <;> linarith only [h]
    calc
      (∑ t∈U r,A.weight t) = ((U r).card:ℝ)*r := by
        trans ∑ _t∈U r,r
        · exact Finset.sum_congr rfl (fun t ht=>(Finset.mem_filter.1 ht).2)
        · simp [nsmul_eq_mul]
      _ = ((U (2-r)).card:ℝ)*r := by rw [balanced r]
      _ = _ := by
        rw [←h]
        symm
        trans ∑ _t∈(Finset.univ.filter (fun t : Fin 4 => 2-A.weight t=r)), r
        · exact Finset.sum_congr rfl (fun t ht=>(Finset.mem_filter.1 ht).2)
        · simp [nsmul_eq_mul]
  rw [Finset.sum_sub_distrib] at eq
  have s : (∑ _t : Fin 4,(2:ℝ))=8 := by norm_num
  rw [s] at eq
  have W := total_weight A
  norm_num at W
  linarith only [W,eq]

end ChipRemainder

open scoped BigOperators

namespace ChipRemainder.Core

abbrev Profile := ℤ × ℤ × ℤ

def dot (u v : Profile) : ℤ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def load (u : Profile) (x y z : ℝ) : ℝ := u.1*x + u.2.1*y + u.2.2*z

def residual (c : Profile) : Profile := (13-c.1,13-c.2.1,13-c.2.2)

def bounded (u v : Profile) : Prop :=
  0 ≤ u.1 ∧ u.1 ≤ v.1 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ v.2.1 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ v.2.2

/-- The center is put first; the two nonzero center multiplicities, when
present, are sorted. The same permutation is applied to all outside profiles. -/
def canonical (c : Profile) : Prop :=
  ∃ h k : Fin 14, 0 < h.val ∧ (k.val = 0 ∨ h.val ≤ k.val) ∧
    c = ((h.val : ℤ),(k.val : ℤ),0)

/-- Small separating directions. The verifier below checks a strict rational
separation of the required aggregate from all legal outside profiles. -/
private def directions : List Profile := [(-3,-3,1),(0,3,-2),(1,0,1),(-3,-2,-3)]

private def blocks (c p : Profile) (D : ℤ) (e : Profile) : Bool :=
  (List.range (14-c.1.toNat)).all fun a =>
    (List.range (14-c.2.1.toNat)).all fun b =>
      let z := (2*D - p.1*(a:ℤ) - p.2.1*(b:ℤ)) / p.2.2
      decide (z < 0 ∨ (residual c).2.2 < z ∨
        dot p ((a:ℤ),(b:ℤ),z) ≠ 2*D ∨ 12*dot e ((a:ℤ),(b:ℤ),z) < dot e (residual c))

private theorem blocks_sound {c p e u : Profile} {D : ℤ}
    (hz : 0 < p.2.2) (hb : bounded u (residual c))
    (hc : 0 ≤ c.1 ∧ 0 ≤ c.2.1) (hu : dot p u = 2*D)
    (H : blocks c p D e = true) : 12*dot e u < dot e (residual c) := by
  rcases hb with ⟨a0,a1,b0,b1,c0,c1⟩
  have ha : u.1.toNat ∈ List.range (14-c.1.toNat) := by
    simp only [List.mem_range]
    simp only [residual] at a1
    omega
  have hb : u.2.1.toNat ∈ List.range (14-c.2.1.toNat) := by
    simp only [List.mem_range]
    simp only [residual] at b1
    omega
  unfold blocks at H
  have E := List.all_eq_true.mp (List.all_eq_true.mp H _ ha) _ hb
  simp only [Int.toNat_of_nonneg a0,Int.toNat_of_nonneg b0] at E
  have C : (2*D - p.1*u.1 - p.2.1*u.2.1) / p.2.2 = u.2.2 := by
    unfold dot at hu
    rw [show 2*D - p.1*u.1 - p.2.1*u.2.1 = u.2.2*p.2.2 by linear_combination -hu,
      Int.mul_ediv_cancel _ hz.ne']
  simp only [C,decide_eq_true_eq] at E
  rcases E with E|E|E|E
  · omega
  · omega
  · exact False.elim (E hu)
  · exact E

private def det (c r : Profile) : ℤ :=
  (c.1-c.2.2)*(r.2.1-r.2.2)-(c.2.1-c.2.2)*(r.1-r.2.2)

private def numerator (c r : Profile) : Profile :=
  let a := (13-25*c.2.2)*(r.2.1-r.2.2)-(c.2.1-c.2.2)*(26-25*r.2.2)
  let b := (c.1-c.2.2)*(26-25*r.2.2)-(13-25*c.2.2)*(r.1-r.2.2)
  (a,b,25*det c r-a-b)

private def signed (s : ℤ) (p : Profile) : Profile := (s*p.1,s*p.2.1,s*p.2.2)

private def check (c r : Profile) (permitDependent : Bool) : Bool :=
  let d := det c r
  let n := numerator c r
  if d = 0 then decide (n.1 ≠ 0 ∨ n.2.1 ≠ 0) || permitDependent
  else
    let p := signed (if d < 0 then -1 else 1) n
    decide (p.1 ≤ 0 ∨ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0) ||
      directions.any (blocks c p (13*|d|))

private theorem cramer (c r : Profile) (x y z : ℝ)
    (total : x+y+z=25/13) (hc : load c x y z=1) (hr : load r x y z=2) :
    (13*(det c r:ℝ))*x=((numerator c r).1:ℝ) ∧
    (13*(det c r:ℝ))*y=((numerator c r).2.1:ℝ) ∧
    (13*(det c r:ℝ))*z=((numerator c r).2.2:ℝ) := by
  let a : ℝ := (c.1:ℝ)-c.2.2
  let b : ℝ := (c.2.1:ℝ)-c.2.2
  let d : ℝ := (r.1:ℝ)-r.2.2
  let e : ℝ := (r.2.1:ℝ)-r.2.2
  have C : 13*(a*x+b*y)=13-25*(c.2.2:ℝ) := by
    dsimp [a,b]
    unfold load at hc
    linear_combination 13*hc - (13*(c.2.2:ℝ))*total
  have R : 13*(d*x+e*y)=26-25*(r.2.2:ℝ) := by
    dsimp [d,e]
    unfold load at hr
    linear_combination 13*hr - (13*(r.2.2:ℝ))*total
  have A : (13*(det c r:ℝ))*x=((numerator c r).1:ℝ) := by
    unfold det numerator
    push_cast
    dsimp [a,b,d,e] at C R
    linear_combination ((r.2.1:ℝ)-r.2.2)*C - ((c.2.1:ℝ)-c.2.2)*R
  have B : (13*(det c r:ℝ))*y=((numerator c r).2.1:ℝ) := by
    unfold det numerator
    push_cast
    dsimp [a,b,d,e] at C R
    linear_combination ((c.1:ℝ)-c.2.2)*R - ((r.1:ℝ)-r.2.2)*C
  refine ⟨A,B,?_⟩
  simp only [numerator,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at A B ⊢
  linear_combination (13*(det c r:ℝ))*total-A-B

private theorem check_sound (c r : Profile) (x y z : ℝ)
    (xp : 0<x) (yp : 0<y) (zp : 0<z)
    (total : x+y+z=25/13) (hc : load c x y z=1) (hr : load r x y z=2)
    (permit : Bool) (ok : check c r permit = true) :
    (det c r = 0 ∧ permit = true) ∨
      ∃ p : Profile, ∃ D : ℤ, 0<p.2.2 ∧
        (D:ℝ)*x=(p.1:ℝ) ∧ (D:ℝ)*y=(p.2.1:ℝ) ∧ (D:ℝ)*z=(p.2.2:ℝ) ∧
        ∃ e, blocks c p D e = true := by
  obtain ⟨A,B,C⟩ := cramer c r x y z total hc hr
  by_cases h : det c r = 0
  · left
    refine ⟨h,?_⟩
    simp [h] at A B
    have A0 : (numerator c r).1=0 := by exact_mod_cast A.symm
    have B0 : (numerator c r).2.1=0 := by exact_mod_cast B.symm
    simpa [check,h,A0,B0] using ok
  · right
    let d := det c r
    let D : ℤ := 13*|d|
    let p := signed (if d < 0 then -1 else 1) (numerator c r)
    have D0 : 0 < D := mul_pos (by decide) (abs_pos.2 h)
    have pA : (D:ℝ)*x=(p.1:ℝ) := by
      rcases lt_or_gt_of_ne h with H|H
      · simp [D,p,d,H,abs_of_neg H,signed,←A]
      · simp [D,p,d,H.not_gt,abs_of_pos H,signed,←A]
    have pB : (D:ℝ)*y=(p.2.1:ℝ) := by
      rcases lt_or_gt_of_ne h with H|H
      · simp [D,p,d,H,abs_of_neg H,signed,←B]
      · simp [D,p,d,H.not_gt,abs_of_pos H,signed,←B]
    have pC : (D:ℝ)*z=(p.2.2:ℝ) := by
      rcases lt_or_gt_of_ne h with H|H
      · simp [D,p,d,H,abs_of_neg H,signed,←C]
      · simp [D,p,d,H.not_gt,abs_of_pos H,signed,←C]
    have dpos : 0 < (D:ℝ) := by exact_mod_cast D0
    have a0 : 0 < p.1 := by exact_mod_cast (pA ▸ mul_pos dpos xp)
    have b0 : 0 < p.2.1 := by exact_mod_cast (pB ▸ mul_pos dpos yp)
    have c0 : 0 < p.2.2 := by exact_mod_cast (pC ▸ mul_pos dpos zp)
    refine ⟨p,D,c0,pA,pB,pC,?_⟩
    have H : (directions.any (blocks c p D)) = true := by
      change (if det c r = 0 then _ else decide (p.1 ≤ 0 ∨ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0) ||
        directions.any (blocks c p D)) = true at ok
      simpa [h,a0.not_ge,b0.not_ge,c0.not_ge] using ok
    obtain ⟨e,_,E⟩ := List.any_eq_true.mp H
    exact ⟨e,E⟩

private def shortRows : List Profile :=
  [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1),
   (3,0,0),(0,3,0),(0,0,3),(2,1,0),(2,0,1),(1,2,0),(1,0,2),(0,2,1),(0,1,2),(1,1,1)]

private theorem mem_shortRows (u : Profile) (h : bounded u (13,13,13))
    (m : 2≤u.1+u.2.1+u.2.2) (M : u.1+u.2.1+u.2.2≤3) : u∈shortRows := by
  rcases u with ⟨a,b,c⟩
  simp only [bounded] at h
  change 2 ≤ a+b+c at m
  change a+b+c ≤ 3 at M
  obtain ⟨a0,_,b0,_,c0,_⟩ := h
  have a3 : a≤3 := by omega
  have b3 : b≤3 := by omega
  have c3 : c≤3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num [shortRows] at *

private def shortCheck (h : Fin 14) : Bool :=
  (List.range 14).all fun k =>
    if h.val = 0 ∨ (k ≠ 0 ∧ k < h.val) then true else
      shortRows.all fun r => check ((h.val:ℤ),(k:ℤ),0) r
        (decide (h.val=1 ∧ k=0 ∧ r=(2,0,0)))

private theorem shortChecks (h : Fin 14) : shortCheck h = true := by
  fin_cases h <;> decide

private def wideCheck (a : Fin 2) : Bool :=
  (List.range 14).all fun b => (List.range 14).all fun c =>
    if b = 0 ∨ b = c then true else check (1,0,0) ((a.val:ℤ),(b:ℤ),(c:ℤ)) false

private theorem wideChecks (a : Fin 2) : wideCheck a = true := by
  fin_cases a <;> decide

private theorem check_impossible (c : Profile) (row : Fin 12 → Profile)
    (hc0 : 0 ≤ c.1 ∧ 0 ≤ c.2.1) (hb : ∀ i, bounded (row i) (residual c))
    (ta : (∑ i, (row i).1) = (residual c).1)
    (tb : (∑ i, (row i).2.1) = (residual c).2.1)
    (tc : (∑ i, (row i).2.2) = (residual c).2.2)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (total : x+y+z=25/13) (hc : load c x y z=1)
    (hr : ∀ i, load (row i) x y z=2)
    (i : Fin 12) (permit : Bool) (ok : check c (row i) permit = true) :
    det c (row i) = 0 ∧ permit = true := by
  rcases check_sound c (row i) x y z hx hy hz total hc (hr i) permit ok with H|H
  · exact H
  · obtain ⟨p,D,hp,pA,pB,pC,e,he⟩ := H
    have hrow (j : Fin 12) : dot p (row j) = 2*D := by
      apply Int.cast_injective (α:=ℝ)
      unfold dot
      push_cast
      rw [←pA,←pB,←pC]
      have E := hr j
      unfold load at E
      linear_combination (D:ℝ)*E
    have E (j : Fin 12) : 12*dot e (row j) < dot e (residual c) :=
      blocks_sound hp (hb j) hc0 (hrow j) he
    have S := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin 12)))
      (f := fun j => 12*dot e (row j)) (g := fun _ => dot e (residual c))
      (fun j _ => (E j).le) ⟨0, Finset.mem_univ _,E 0⟩
    have eq : (∑ j, dot e (row j)) = dot e (residual c) := by
      simp only [dot,Finset.sum_add_distrib,←Finset.mul_sum,ta,tb,tc]
    rw [←Finset.mul_sum,eq] at S
    simpa using S

/-- In the thirteen-chip core with twelve outside tracks, three positive real
weights cannot meet all the quotas. The rows list chip counts of the three
types, and their column totals are exactly the counts not placed centrally. -/
theorem no_three_types (c : Profile) (row : Fin 12 → Profile) (canon : canonical c)
    (hb : ∀ i, bounded (row i) (residual c))
    (ta : (∑ i, (row i).1) = (residual c).1)
    (tb : (∑ i, (row i).2.1) = (residual c).2.1)
    (tc : (∑ i, (row i).2.2) = (residual c).2.2)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (total : x+y+z=25/13) (hc : load c x y z=1) (hr : ∀ i, load (row i) x y z=2)
    (minTwo : ∀ i, 2≤(row i).1+(row i).2.1+(row i).2.2) : False := by
  obtain ⟨a,b,a0,ab,rfl⟩ := canon
  let c : Profile := ((a.val:ℤ),(b.val:ℤ),0)
  change load c x y z=1 at hc
  change (∑ i,(row i).2.1)=(residual c).2.1 at tb
  have c0 : 0 ≤ c.1 ∧ 0 ≤ c.2.1 := by exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩
  obtain ⟨i,hi⟩ : ∃ i, (row i).1+(row i).2.1+(row i).2.2 ≤ 3 := by
    by_contra! hn
    have S := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 12)))
      (f := fun _ => (4:ℤ)) (g := fun i => (row i).1+(row i).2.1+(row i).2.2)
      (fun i _ => by have := hn i; omega)
    simp [Finset.sum_add_distrib,ta,tb,tc,residual,c] at S
    omega
  have allBound (j : Fin 12) : bounded (row j) (13,13,13) := by
    have H := hb j
    simp only [bounded,residual,Prod.fst,Prod.snd] at H ⊢
    change 0≤(a.val:ℤ) ∧ 0≤(b.val:ℤ) at c0
    omega
  have A := shortChecks a
  unfold shortCheck at A
  have B := List.all_eq_true.mp A b.val (List.mem_range.mpr b.isLt)
  have guard : ¬(a.val=0 ∨ (b.val≠0 ∧ b.val<a.val)) := by omega
  simp only [if_neg guard] at B
  let possible : Bool := decide (a.val=1 ∧ b.val=0 ∧ row i=(2,0,0))
  have ok : check c (row i) possible = true :=
    List.all_eq_true.mp B _ (mem_shortRows _ (allBound i) (minTwo i) hi)
  have dep := (check_impossible c row c0 hb ta tb tc x y z hx hy hz total hc hr i possible ok).2
  have vals : a.val=1 ∧ b.val=0 ∧ row i=(2,0,0) := of_decide_eq_true dep
  have cc : c=(1,0,0) := by simp [c,vals.1,vals.2.1]
  have xx : x=1 := by
    rw [cc,load] at hc
    norm_num at hc
    exact hc
  obtain ⟨j,jh⟩ : ∃ j, 0 < (row j).2.1 := by
    by_contra! h
    have E : (∑ j,(row j).2.1)=0 := Finset.sum_eq_zero fun j _ =>
      le_antisymm (h j) (hb j).2.2.1
    rw [tb,cc] at E
    norm_num [residual] at E
  have jne : (row j).2.1 ≠ (row j).2.2 := by
    intro eq
    have E := hr j
    unfold load at E
    rw [←eq,xx] at E
    have F : 13*(row j).1+12*(row j).2.1=26 := by
      apply Int.cast_injective (α:=ℝ)
      push_cast
      have W := total
      rw [xx] at W
      linear_combination 13*E-13*((row j).2.1:ℝ)*W
    have H := (hb j).1
    omega
  let u := row j
  have Ju := allBound j
  rcases Ju with ⟨u0,u1,v0,v1,w0,w1⟩
  have hU : u.1.toNat < 2 := by
    have E := hr j
    change (u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*z=2 at E
    change 0≤u.1 at u0
    change 0≤u.2.2 at w0
    change 0<u.2.1 at jh
    rw [xx,mul_one] at E
    have Y : 0<(u.2.1:ℝ)*y := mul_pos (by exact_mod_cast jh) hy
    have Z : 0≤(u.2.2:ℝ)*z := mul_nonneg (by exact_mod_cast w0) hz.le
    have d : (u.1:ℝ)<2 := by linarith only [E,Y,Z]
    have d' : u.1<2 := by exact_mod_cast d
    omega
  have hV : u.2.1.toNat < 14 := by change 0≤u.2.1 at v0; change u.2.1≤13 at v1; omega
  have hW : u.2.2.toNat < 14 := by change 0≤u.2.2 at w0; change u.2.2≤13 at w1; omega
  let f : Fin 2 := ⟨u.1.toNat,hU⟩
  have A := wideChecks f
  unfold wideCheck at A
  have H := List.all_eq_true.mp (List.all_eq_true.mp A _ (List.mem_range.mpr hV))
    _ (List.mem_range.mpr hW)
  have ne : u.2.1.toNat ≠ u.2.2.toNat := by
    change u.2.1≠u.2.2 at jne
    change 0≤u.2.1 at v0
    change 0≤u.2.2 at w0
    omega
  have ng : ¬(u.2.1.toNat=0 ∨ u.2.1.toNat=u.2.2.toNat) := by
    change 0<u.2.1 at jh
    omega
  have J : check c (row j) false = true := by
    change check c u false = true
    rw [cc]
    have eq : ((u.1.toNat:ℤ),(u.2.1.toNat:ℤ),(u.2.2.toNat:ℤ)) = u := by
      apply Prod.ext
      · exact Int.toNat_of_nonneg u0
      · exact Prod.ext (Int.toNat_of_nonneg v0) (Int.toNat_of_nonneg w0)
    simpa only [if_neg ng,f,eq] using H
  exact Bool.noConfusion (check_impossible c row c0 hb ta tb tc x y z hx hy hz total hc hr j false J).2

end ChipRemainder.Core

open scoped BigOperators

namespace ChipRemainder

private theorem canonical_three_impossible (A : Allocation (Fin 3) (Fin 12) 13)
    (hn : ∀ u, A.weight u≠2) (z : A.center 2=0) (p : 0<A.center 0)
    (order : A.center 1=0 ∨ A.center 0≤A.center 1) : False := by
  let c : Core.Profile := (A.center 0,A.center 1,A.center 2)
  let r (e : Fin 12) : Core.Profile := (A.outside 0 e,A.outside 1 e,A.outside 2 e)
  have col (u : Fin 3) : (∑ e, (A.outside u e:ℤ))=13-(A.center u:ℤ) := by
    have Q := congrArg (fun n : ℕ => (n:ℤ)) (A.quota u)
    push_cast at Q
    omega
  have colMax (u : Fin 3) : A.center u < 14 := by have := A.quota u; omega
  have canon : Core.canonical c := by
    refine ⟨⟨A.center 0,colMax 0⟩,⟨A.center 1,colMax 1⟩,p,order,?_⟩
    simp [c,z]
  have bounds (e : Fin 12) (u : Fin 3) :
      0≤(A.outside u e:ℤ) ∧ (A.outside u e:ℤ)≤13-(A.center u:ℤ) := by
    have Q := Finset.single_le_sum (s:=(Finset.univ : Finset (Fin 12)))
      (f:=fun e=>(A.outside u e:ℤ)) (fun _ _=>Int.natCast_nonneg _) (Finset.mem_univ e)
    rw [col u] at Q
    exact ⟨Int.natCast_nonneg _,Q⟩
  have hb (e : Fin 12) : Core.bounded (r e) (Core.residual c) :=
    ⟨(bounds e 0).1,(bounds e 0).2,(bounds e 1).1,(bounds e 1).2,(bounds e 2).1,(bounds e 2).2⟩
  have Hc : Core.load c (A.weight 0) (A.weight 1) (A.weight 2)=1 := by
    simpa only [Core.load,c,Fin.sum_univ_three,Int.cast_natCast] using A.center_load
  have Hr (e : Fin 12) : Core.load (r e) (A.weight 0) (A.weight 1) (A.weight 2)=2 := by
    simpa only [Core.load,r,Fin.sum_univ_three,Int.cast_natCast] using A.outside_load e
  have total : A.weight 0+A.weight 1+A.weight 2=25/13 := by
    have W := total_weight A
    norm_num [Fin.sum_univ_three] at W
    linarith only [W]
  have minTwo (e : Fin 12) : 2≤(r e).1+(r e).2.1+(r e).2.2 := by
    have H := outside_count_ge A hn e
    simp only [Fin.sum_univ_three] at H
    dsimp [r]
    exact_mod_cast H
  exact Core.no_three_types c r canon hb (col 0) (col 1) (col 2)
    _ _ _ (A.positive 0) (A.positive 1) (A.positive 2) total Hc Hr minTwo

private theorem thirteen_no_three_core (A : Allocation (Fin 3) (Fin 12) 13)
    (hn : ∀ u, A.weight u≠2) : False := by
  obtain ⟨z,hz⟩ : ∃ z, A.center z=0 := by
    by_contra! opposite
    have W := total_weight A
    norm_num at W
    have L : (∑ t,A.weight t) ≤ ∑ t,(A.center t:ℝ)*A.weight t := by
      apply Finset.sum_le_sum
      intro t _
      have H : (1:ℝ)≤A.center t := by exact_mod_cast Nat.pos_of_ne_zero (opposite t)
      simpa using mul_le_mul_of_nonneg_right H (A.positive t).le
    rw [A.center_load] at L
    linarith only [W,L]
  let B := A.reindex (Equiv.swap (2 : Fin 3) z) (Equiv.refl (Fin 12))
  have zB : B.center 2=0 := by simpa [B,Allocation.reindex] using hz
  have nB (u : Fin 3) : B.weight u≠2 := hn _
  have posB : 1 ≤ B.center 0+B.center 1 := by
    have H := all_center_nonempty B
    simpa only [Fin.sum_univ_three,zB,add_zero] using H
  by_cases O : B.center 0=0 ∨ (B.center 1≠0 ∧ B.center 1<B.center 0)
  · let C := B.reindex (Equiv.swap (0 : Fin 3) 1) (Equiv.refl (Fin 12))
    have eq0 : C.center 0=B.center 1 := by simp [C,Allocation.reindex]
    have eq1 : C.center 1=B.center 0 := by simp [C,Allocation.reindex]
    have eq2 : C.center 2=0 := by
      change B.center ((Equiv.swap (0 : Fin 3) 1) 2)=0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact zB
    refine canonical_three_impossible C (fun t=>nB _) eq2 ?_ ?_
    · rw [eq0]; omega
    · rw [eq0,eq1]; omega
  · exact canonical_three_impossible B nB zB (by omega) (by omega)

theorem remainder_thirteen_lower (q t : ℕ) (A : Allocation (Fin t) (Fin (13*q+12)) 13) : q+4≤t := by
  by_contra! h
  rcases thirteen_small_core q t (by omega) A with ⟨B,hn⟩ | ⟨B,hn⟩
  · exact thirteen_no_three_core B hn
  · exact thirteen_no_four_core B hn

end ChipRemainder

open ChipRemainder

/-- Exact minimum number of types in each full-remainder weighted allocation. -/
theorem solution (q : ℕ) :
    ExactMinimum 5 (5*q+4) (q+3) ∧
    ExactMinimum 7 (7*q+6) (q+3) ∧
    ExactMinimum 11 (11*q+10) (q+3) ∧
    ExactMinimum 13 (13*q+12) (q+4) := by
  exact ⟨⟨remainder_five q,fun s A=> remainder_lower 5 q s (by decide) A⟩,
    ⟨remainder_seven q,fun s A=> remainder_lower 7 q s (by decide) A⟩,
    ⟨remainder_eleven q,fun s A=> remainder_lower 11 q s (by decide) A⟩,
    ⟨remainder_thirteen_upper q,fun s A=> remainder_thirteen_lower q s A⟩⟩
