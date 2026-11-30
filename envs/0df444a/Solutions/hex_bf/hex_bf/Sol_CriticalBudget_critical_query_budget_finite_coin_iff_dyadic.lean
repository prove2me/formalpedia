-- Prove2me | solution 1 for CriticalBudget.critical_query_budget_finite_coin_iff_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:29:37.678605+00:00
-- url     : https://prove2.me/submissions/3b88ba4a-cf5d-4139-8837-6bc8130447cc

import Definitions.hex_53.hex_12.Def_B66P0305
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open CriticalBudget
private def path {M : ℕ} : Test M → Finset (Fin M)
  | .leaf _ => ∅
  | .ask i _ no => insert i (path no)
private theorem trace {M : ℕ} (d : Test M) : (path d).card≤depth d ∧ ∀ i ∉ path d, run {i} d=run ∅ d := by
  induction d with
  | leaf v => exact ⟨by simp [path,depth],fun _ _ => rfl⟩
  | ask x a b ha hb =>
    refine ⟨(Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hb.1.trans (le_max_right _ _)) 1),?_⟩
    intro i hi; simp only [path,Finset.mem_insert,not_or] at hi
    simpa [run,Ne.symm hi.1] using hb.2 i hi.2

private theorem necessary {M q : ℕ} (hm : 0<M) (hq : q≤M) {e : ℝ} (crit : (q:ℝ)*(1-e)=M*(1-2*e))
    (fe : feasible M q e) : dyadic e := by
  classical
  obtain ⟨b,I,s,d,size,dep,err,one⟩ := fe
  let a := (s.filter (fun j => run ∅ (d j))).card
  refine ⟨b,a,le_antisymm ?_ err⟩
  let z := s.filter (fun j => !run ∅ (d j))
  have part : z.card + a = 2^b := by
    rw [←size]; simpa [z,a] using (Finset.card_filter_add_card_filter_not (s:=s) (fun j => run ∅ (d j)=false))
  have sumBound (i : Fin M) :
      (∑ j ∈ z, if i ∉ path (d j) then (1:ℝ) else 0) ≤ e*(2^b:ℕ) := by
    rw [Finset.sum_boole]; apply le_trans _ (one i)
    exact_mod_cast Finset.card_le_card (show z.filter (fun j => i ∉ path (d j)) ⊆ s.filter (fun j => !run {i} (d j)) from by
      intro j hj; obtain ⟨hzj,hij⟩ := Finset.mem_filter.mp hj
      obtain ⟨hsj,flag⟩ := Finset.mem_filter.mp hzj
      exact Finset.mem_filter.mpr ⟨hsj,by simpa [(trace (d j)).2 i hij] using flag⟩)
  have total : (z.card:ℝ)*((M:ℝ)-q) ≤ (M:ℝ)*(e*(2^b:ℕ)) := by
    calc
      _ = ∑ _j ∈ z, ((M:ℝ)-q) := by simp [mul_sub]
      _ ≤ ∑ j ∈ z, ∑ i : Fin M, if i ∉ path (d j) then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum; intro j hj
        have h := (trace (d j)).1.trans (dep j (Finset.mem_filter.mp hj).1)
        have cp : (Finset.univ.filter fun i => i ∉ path (d j)) = (path (d j))ᶜ := by ext; simp
        rw [Finset.sum_boole,cp]
        rw [Finset.card_compl,Fintype.card_fin,Nat.cast_sub (h.trans hq)]
        exact sub_le_sub_left (by exact_mod_cast h) _
      _ = ∑ i : Fin M, ∑ j ∈ z, if i ∉ path (d j) then (1:ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ _i : Fin M, e*(2^b:ℕ) := Finset.sum_le_sum (fun i _ => sumBound i)
      _ = _ := by simp
  have pa : (z.card:ℝ)+a=((2^b:ℕ):ℝ) := by exact_mod_cast part
  have eq := congrArg (fun x : ℝ => x*((2^b:ℕ):ℝ)) crit
  change _ * _ = _ * _ at eq
  rcases lt_or_eq_of_le hq with lt | rfl
  · have pos : 0<(M:ℝ)-q := by exact sub_pos.mpr (by exact_mod_cast lt)
    apply le_of_mul_le_mul_right _ pos
    nlinarith [congrArg (fun x : ℝ => x*((M:ℝ)-q)) pa]
  · have pos : (0:ℝ)<q := by exact_mod_cast hm
    have zero : e=0 := (mul_eq_zero.mp (show (q:ℝ)*e=0 by linarith)).resolve_left pos.ne'
    simp [zero]

private def scan {M : ℕ} : List (Fin M) → Test M
  | [] => .leaf false
  | i::l => .ask i (.leaf true) (scan l)
private theorem scans {M : ℕ} (l : List (Fin M)) : depth (scan l)=l.length ∧ run ∅ (scan l)=false ∧
    ∀ i, run {i} (scan l)=decide (i∈l) := by
  induction l with
  | nil => simp [scan,depth,run]
  | cons a l ih => refine ⟨by simp [scan,depth,ih.1],by simp [scan,run,ih.2.1],?_⟩
                   intro i; by_cases h : i=a
                   · subst i; simp [scan,run]
                   · simp [scan,run,ih.2.2,h,Ne.symm h]

private def block {M R : ℕ} (hm : 0<M) (q : ℕ) (j : Fin R) : Finset (Fin M) :=
  Finset.univ.image (fun c : Fin q => (⟨(j.val*q+c.val)%M,Nat.mod_lt _ hm⟩ : Fin M))
private theorem balanced {M R D q : ℕ} (hm : 0<M) (hq : 0<q) (leq : q≤M) (eq : R*q=D*M) (i : Fin M) :
    D ≤ (Finset.univ.filter fun j : Fin R => i ∈ block hm q j).card := by
  classical
  let row (k : Fin D) : Fin R := ⟨(k.val*M+i.val)/q,(Nat.div_lt_iff_lt_mul hq).mpr (by
    rw [eq]; have h := Nat.mul_le_mul_right M k.isLt; nlinarith [i.isLt])⟩
  have inj : Function.Injective row := by
    apply StrictMono.injective; intro a b hab
    change (a.val*M+i.val)/q < (b.val*M+i.val)/q
    calc
      _ < (a.val*M+i.val+q)/q := by rw [Nat.add_div_right _ hq]; omega
      _ ≤ _ := Nat.div_le_div_right (by have h := Nat.mul_le_mul_right M (show a.val+1≤b.val from hab); nlinarith)
  have mem (k : Fin D) : i ∈ block hm q (row k) := by
    let x := k.val*M+i.val
    refine Finset.mem_image.mpr ⟨⟨x%q,Nat.mod_lt _ hq⟩,Finset.mem_univ _,Fin.ext ?_⟩
    change (x/q*q+x%q)%M=i.val; rw [Nat.div_add_mod']; simp [x,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  have sub : Finset.univ.image row ⊆ (Finset.univ.filter fun j : Fin R => i∈block hm q j) := by
    intro j hj; obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj; simp [mem]
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

private theorem sufficient {M q : ℕ} (hm : 0<M) (hq : q≤M) {e : ℝ} (half : e<1/2)
    (crit : (q:ℝ)*(1-e)=M*(1-2*e)) (dy : dyadic e) : feasible M q e := by
  classical
  obtain ⟨b,a,ea⟩ := dy
  let N := 2^b
  have np : (0:ℝ)<N := by dsimp [N]; positivity
  have ha : 2*a≤N := by exact_mod_cast (show (2:ℝ)*a≤N by nlinarith [mul_lt_mul_of_pos_right half np])
  let R := N-a; let D := N-2*a
  have ra : R+a=N := Nat.sub_add_cancel (by omega)
  have da : D+2*a=N := Nat.sub_add_cancel ha
  have rp : (R:ℝ)+a=N := by exact_mod_cast ra
  have dp : (D:ℝ)+2*a=N := by exact_mod_cast da
  have hn : e*(N:ℝ)=a := ea
  have balance : R*q=D*M := by
    have h : (R:ℝ)*q=D*M := by
      nlinarith [congrArg (fun x : ℝ => x*(N:ℝ)) crit,congrArg (fun x : ℝ => x*q) rp,congrArg (fun x : ℝ => x*M) dp,congrArg (fun x : ℝ => x*q) hn,congrArg (fun x : ℝ => x*M) hn]
    exact_mod_cast h
  have hqp : 0<q := by
    by_contra! h
    have : q=0 := by omega
    rw [this] at crit
    push_cast at crit
    nlinarith [mul_pos (show 0<(M:ℝ) by exact_mod_cast hm) (show 0<1-2*e by linarith)]
  let tree : (Fin a ⊕ Fin R) → Test M := Sum.elim (fun _ => .leaf true) (fun j => scan (block hm q j).toList)
  refine ⟨b,Fin a ⊕ Fin R,Finset.univ,tree,?_,?_,?_,?_⟩
  · simpa [N,add_comm] using ra
  · intro j _; cases j with
    | inl j => simp [tree,depth]
    | inr j => change depth (scan _)≤q; rw [(scans _).1,Finset.length_toList]; exact (Finset.card_image_le).trans (by simp)
  · rw [←Finset.sum_boole (R:=ℝ),Fintype.sum_sum_type,ea]; simp [tree,run,(scans _).2.1]
  · intro i
    have part := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin R))) (fun j => i∈block hm q j)
    have bound := balanced hm hqp hq balance i
    rw [Finset.card_univ,Fintype.card_fin] at part
    have good : (Finset.univ.filter fun j : Fin R => i∉block hm q j).card≤a := by omega
    rw [←Finset.sum_boole (R:=ℝ),Fintype.sum_sum_type,ea]
    have eqsum : (∑ j : Fin R, if i∈block hm q j then (0:ℝ) else 1) =
        ((Finset.univ.filter fun j : Fin R => i∉block hm q j).card:ℝ) := by
      simpa only [ite_not] using Finset.sum_boole (R:=ℝ) (fun j : Fin R => i∉block hm q j) Finset.univ
    simpa [tree,run,(scans _).2.2] using eqsum.le.trans (show ((Finset.univ.filter fun j : Fin R => i∉block hm q j).card:ℝ)≤a by exact_mod_cast good)

theorem solution (M q : ℕ) (hm : 0<M) (hq : q≤M) (e : ℝ) (_he : 0≤e) (half : e<1/2)
    (crit : (q:ℝ)*(1-e)=M*(1-2*e)) : CriticalBudget.feasible M q e ↔ CriticalBudget.dyadic e := by
  exact ⟨necessary hm hq crit,sufficient hm hq half crit⟩
