-- Prove2me | solution 1 for compress_single_mark_orders_to_finitely_many_gap_vertices
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:36:10.056124+00:00
-- url     : https://prove2.me/submissions/e7d43ea1-01b3-4442-849b-66ec0a29e20d

import Definitions.hex_bc.hex_f4.Def_B66S0201
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SingleMark

private noncomputable def level {h m : ℕ} (g : Gaps h m) (k : ℕ) : ℝ :=
  if k=0 then 0 else if hk : k-1<h then (g.before ⟨k-1,hk⟩).val else m

private theorem levelNext {h m : ℕ} (g : Gaps h m) (k : ℕ) : level g k≤level g (k+1) := by
  by_cases z : k=0
  · subst k
    simp [level]
    split <;> positivity
  have nn : k+1≠0 := by omega
  by_cases a : k<h
  · have b : k-1<h := by omega
    simp only [level,z,nn,if_false,show k+1-1=k by omega,dif_pos a,dif_pos b]
    exact_mod_cast g.ordered (show (⟨k-1,b⟩ : Fin h)≤⟨k,a⟩ from Nat.sub_le _ _)
  · simp only [level,z,nn,if_false,show k+1-1=k by omega,dif_neg a]
    split
    · rename_i b
      exact_mod_cast (Nat.le_of_lt_succ (g.before ⟨k-1,b⟩).isLt)
    · exact le_rfl

private theorem telescopes (f : ℕ → ℝ) (t : ℕ) :
    (∑ i∈Finset.range t, (f (i+1)-f i))=f t-f 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ,ih]; ring

private theorem splitGaps {h m : ℕ} (g : Gaps h m) :
    ∃ w : Fin (h+1) → ℝ, (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧
      ∀ i : Fin h, ((g.before i).val:ℝ)=∑ j,w j*((((cut h m j).before i).val):ℝ) := by
  classical
  by_cases m0 : m=0
  · subst m
    refine ⟨fun j => if j=0 then 1 else 0,fun j => by simp only []; split <;> positivity,by simp,fun i => ?_⟩
    have b : (g.before i).val=0 := by have := (g.before i).isLt; omega
    simp [b,cut]
  let w : Fin (h+1) → ℝ := fun j => (level g (j.val+1)-level g j.val)/(m:ℝ)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero m0)
  have long (t : ℕ) (ht : t≤h+1) :
      (∑ j∈Finset.range t,(level g (j+1)-level g j)/(m:ℝ))=level g t/(m:ℝ) := by
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    rw [telescopes,show level g 0=0 by simp [level],sub_zero]
  refine ⟨w,fun j => div_nonneg (sub_nonneg.mpr (levelNext g _)) mp.le,?_,fun i => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun j => (level g (j+1)-level g j)/(m:ℝ)),long _ le_rfl]
    simp [level,m0,show h+1-1=h by omega]
  · have rep : ∀ j : Fin (h+1), (((cut h m j).before i).val:ℝ)=if j.val≤i.val then (m:ℝ) else 0 := by
      intro j; by_cases a : j.val≤i.val
      · simp [cut,a,not_lt_of_ge a]
      · simp [cut,a,Nat.lt_of_not_ge a]
    simp only [rep,w,mul_ite,mul_zero,div_mul_cancel₀ _ mp.ne']
    rw [Fin.sum_univ_eq_sum_range (fun j => if j≤i.val then level g (j+1)-level g j else 0)]
    rw [←Finset.sum_filter]
    have fil : (Finset.range (h+1)).filter (·≤i.val)=Finset.range (i.val+1) := by
      ext n; simp; have := i.isLt; omega
    rw [fil,telescopes,show level g 0=0 by simp [level],sub_zero]
    simp [level,show i.val+1-1=i.val by omega,i.isLt]

private theorem sumWeight {ι : Type*} [Fintype ι] (w : ι → ℝ) (one : (∑ j,w j)=1) (a b : ℝ)
    (x : ι → ℝ) : (∑ j,w j*(a+b*x j))=a+b*(∑ j,w j*x j) := by
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,one,one_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros; ring

private theorem ordinaryMix {h m : ℕ} (a : ℝ) (c : Fin h → ℝ) (σ : Equiv.Perm (Fin h))
    (g : Gaps h (m-1)) (w : Fin (h+1)→ℝ) (w1 : (∑ j,w j)=1)
    (gexact : ∀ i : Fin h,((g.before i).val:ℝ)=∑ j,w j*((((cut h (m-1) j).before i).val):ℝ)) :
    vector a c (.ordinaryLast σ g) = ∑ j,w j • vector a c (.ordinaryLast σ (cut h (m-1) j)) := by
  funext coordinate
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  cases coordinate with
  | some i =>
    simp only [vector]
    let b := ∑ k ∈ Finset.univ.filter (fun k => k≤σ.symm i),c (σ k)
    let x := fun j : Fin (h+1) => (((cut h (m-1) j).before (σ.symm i)).val:ℝ)
    change a*((g.before (σ.symm i)).val:ℝ)+b=∑ j,w j*(a*x j+b)
    simp only [add_comm (a*_) b,sumWeight _ w1,gexact]
    rfl
  | none =>
    simp only [vector,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,w1,one_mul,
      div_eq_mul_inv,←mul_assoc]
    congr 1
    congr 1
    calc
      _ = ∑ i : Fin h, c (σ i)*((m:ℝ)-(∑ j,w j*(((cut h (m-1) j).before i).val:ℝ))) := by
        apply Finset.sum_congr rfl; intro i _; rw [gexact]
      _ = _ := by
        rw [show (∑ j,w j * ∑ i : Fin h, c (σ i)*((m:ℝ)-(((cut h (m-1) j).before i).val:ℝ))) =
            ∑ i : Fin h, ∑ j,w j*(c (σ i)*((m:ℝ)-(((cut h (m-1) j).before i).val:ℝ))) by simp only [Finset.mul_sum]; exact Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        have H := sumWeight w w1 (c (σ i)*(m:ℝ)) (-c (σ i)) (fun j => (((cut h (m-1) j).before i).val:ℝ))
        calc
          _ = c (σ i)*(m:ℝ) + (-c (σ i))*∑ j,w j*(((cut h (m-1) j).before i).val:ℝ) := by ring
          _ = _ := by rw [←H]; apply Finset.sum_congr rfl; intros; ring

private theorem specialMix {h m : ℕ} (a : ℝ) (c : Fin h→ℝ) (σ : Equiv.Perm (Fin h))
    (g : Gaps (h-1) m) (w : Fin ((h-1)+1)→ℝ) (w1 : (∑ j,w j)=1)
    (gexact : ∀ i : Fin (h-1),((g.before i).val:ℝ)=∑ j,w j*((((cut (h-1) m j).before i).val):ℝ)) :
    vector a c (.specialLast σ g) = ∑ j,w j • vector a c (.specialLast σ (cut (h-1) m j)) := by
  funext coordinate
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  cases coordinate with
  | some i =>
    simp only [vector]
    by_cases hi : (σ.symm i).val<h-1
    · simp only [dif_pos hi]
      let x := fun j : Fin ((h-1)+1) => (((cut (h-1) m j).before ⟨(σ.symm i).val,hi⟩).val:ℝ)
      let b := ∑ k ∈ Finset.univ.filter (fun k => k≤σ.symm i), c (σ k)
      change a * (g.before ⟨_,hi⟩).val + b = ∑ j,w j*(a*x j+b)
      simp only [add_comm (a*_) b,sumWeight _ w1,gexact]
      rfl
    · simp only [dif_neg hi,←Finset.sum_mul,w1,one_mul]
  | none =>
    simp only [vector, mul_add,Finset.sum_add_distrib,←Finset.sum_mul,w1,one_mul,
      div_eq_mul_inv,←mul_assoc]
    congr 1
    congr 1
    let cc := fun i : Fin (h-1) => c (σ (Fin.castLE (Nat.sub_le h 1) i))
    change (∑ i,cc i*((m:ℝ)-(g.before i).val)) = ∑ j,w j*(∑ i,cc i*((m:ℝ)-((cut (h-1) m j).before i).val))
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    apply Finset.sum_congr rfl
    intro i _
    have H := sumWeight w w1 (cc i*(m:ℝ)) (-cc i) (fun j => (((cut (h-1) m j).before i).val:ℝ))
    rw [gexact]
    calc
      _ = cc i*(m:ℝ) + (-cc i)*∑ j,w j*(((cut (h-1) m j).before i).val:ℝ) := by ring
      _ = _ := by rw [←H]; apply Finset.sum_congr rfl; intros; ring

end SingleMark

open SingleMark

theorem solution (h m : ℕ) (hh : 0<h) (a : ℝ) (c : Fin h → ℝ) :
    (Fintype.card (Representative h)=(2*h+1)*h.factorial) ∧
    convexHull ℝ (Set.range (vector (m:=m) a c)) =
      convexHull ℝ (Set.range (vector a c ∘ representative m)) := by
  classical
  constructor
  · simp [Representative,Fintype.card_perm,show h-1+1=h by omega]; ring
  · apply Set.Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨o,rfl⟩
      cases o with
      | ordinaryLast σ g =>
        obtain ⟨w,wp,w1,exc⟩ := splitGaps g
        rw [ordinaryMix a c σ g w w1 exc]
        apply (convex_convexHull ℝ _).sum_mem (fun j _ => wp j) w1
        intro j _
        exact subset_convexHull ℝ _ ⟨(σ,.inl j),rfl⟩
      | specialLast σ g =>
        obtain ⟨w,wp,w1,exc⟩ := splitGaps g
        rw [specialMix a c σ g w w1 exc]
        apply (convex_convexHull ℝ _).sum_mem (fun j _ => wp j) w1
        intro j _
        exact subset_convexHull ℝ _ ⟨(σ,.inr j),rfl⟩
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨v,rfl⟩
      exact subset_convexHull ℝ _ ⟨representative m v,rfl⟩
