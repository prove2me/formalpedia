-- Prove2me | solution 1 for StarQuotient.two_stars_have_a_quadratic_pareto_frontier
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:19:38.313146+00:00
-- url     : https://prove2.me/submissions/1925749a-2868-4878-baa2-04787a737c49

import Definitions.hex_bf.hex_59.Def_B66P0604
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
open StarQuotient MvPolynomial
private theorem divgeom {R : Type*} [CommRing R] (z : R) (i : ℕ) :
    z^(i+2)=z+(z^2-z)*(∑ n ∈ Finset.range (i+1),z^n) := by
  have h := mul_geom_sum z (i+1); rw [show z^2-z=z*(z-1) by ring,mul_assoc,h,pow_succ z (i+1)]; ring
private theorem formal {k : ℕ} (b : Bool) (a : Finset (Fin k)) :
    star k b = delta (x k b)*center b a + ∑ i,delta (y b i)*leaf b a i := by
  unfold StarQuotient.star center; simp_rw [Finset.mul_sum]; rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; by_cases h : i∈a
  · simp only [leaf,exponent,if_pos h,pow_one,delta,geom]; rw [divgeom (y b i) i.val]; ring
  · simp [leaf,exponent,h]
private theorem leafdeg {k : ℕ} (b : Bool) (a : Finset (Fin k)) (i : Fin k) :
    (leaf b a i).totalDegree = if i∈a then i.val+2 else 0 := by
  classical
  by_cases h : i∈a
  · simp only [leaf,if_pos h]; apply le_antisymm
    · apply (totalDegree_mul ..).trans
      have dx : (delta (x k b)).totalDegree ≤ 2 := (totalDegree_sub ..).trans (by simp [x,totalDegree_X_pow])
      have dy : (geom (y b i) (i.val+1)).totalDegree ≤ i.val := by
        apply totalDegree_finsetSum_le; intro j hj; rw [y,totalDegree_X_pow]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      omega
    · let z := (X () : MvPolynomial Unit (ZMod 2))
      let f := fun _ : Bool × Option (Fin k) => ()
      have e : rename f (delta (x k b)*geom (y b i) (i.val+1))=z^(i.val+2)-z := by
        simp only [delta,geom,x,y,map_mul,map_sub,map_pow,map_sum,rename_X]; change (z^2-z)*_=_
        linear_combination -(divgeom z i.val)
      have hlow : (-z).totalDegree < (z^(i.val+2)).totalDegree := by simp [z,totalDegree_X_pow]
      have B := totalDegree_rename_le f (delta (x k b)*geom (y b i) (i.val+1))
      rw [e,sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt hlow] at B
      simpa [z,totalDegree_X_pow] using B
  · simp [leaf,h]
private theorem ep {k : ℕ} (a : Finset (Fin k)) (i : Fin k) : 0<exponent a i := by unfold exponent; split <;> omega
private theorem cdeg {k : ℕ} (b : Bool) (a : Finset (Fin k)) :
    (center b a).totalDegree=Finset.univ.sup (exponent a) := by
  classical
  apply le_antisymm
  · apply totalDegree_finsetSum_le; intro i _; simpa [y,totalDegree_X_pow] using Finset.le_sup (f:=exponent a) (Finset.mem_univ i)
  · apply Finset.sup_le; intro i _
    let m := Finsupp.single (b,some i) (exponent a i)
    have coeff1 : coeff m (center b a)=1 := by
      rw [center,coeff_sum,Finset.sum_eq_single i]; · simp [m,y,coeff_X_pow]
      · intro j _ hji; have ne : Finsupp.single (b,some j) (exponent a j) ≠ m := by
          intro h; have g := congrArg (fun u : (Bool × Option (Fin k)) →₀ ℕ => u (b,some j)) h
          have hn : (b,some i)≠(b,some j) := by simpa using Ne.symm hji
          simp [m,Finsupp.single_apply,hn,Ne.symm hn] at g; exact (ep a j).ne' g
        simp [y,coeff_X_pow,ne]
      · simp
    have hmem := mem_support_iff.mpr (show coeff m (center b a)≠0 by rw [coeff1]; exact one_ne_zero)
    simpa [m] using le_totalDegree hmem
private def cost {k : ℕ} (a : Finset (Fin k)) := ∑ i : Fin k, if i∈a then i.val+2 else 0
private theorem snd {k : ℕ} (b : Bool) (a : Finset (Fin k)) : (score b a).2=cost a := by simp only [score,cost,leafdeg]
private theorem fst {k : ℕ} (b : Bool) (a : Finset (Fin k)) : (score b a).1=Finset.univ.sup (exponent a) := cdeg b a
private theorem first {k : ℕ} (hk : 0<k) (b : Bool) (h : Fin (k+1)) : (score b (early h)).1=h.val+1 := by
  classical
  rw [fst]; apply le_antisymm
  · apply Finset.sup_le; intro i _; simp only [exponent,early,Finset.mem_filter,Finset.mem_univ,true_and]; split <;> omega
  · by_cases hz : h.val=0
    · let i : Fin k := ⟨0,hk⟩; exact le_trans (by have := ep (early h) i; omega) (Finset.le_sup (f:=exponent (early h)) (Finset.mem_univ i))
    · let i : Fin k := ⟨h.val-1,by have := h.isLt; omega⟩
      have vi : i.val+2=h.val+1 := by dsimp [i]; omega
      have e : exponent (early h) i=h.val+1 := by
        have nn : i∉early h := by intro H; have := (Finset.mem_filter.mp H).2; omega
        simpa only [exponent,if_neg nn] using vi
      rw [←e]; exact Finset.le_sup (Finset.mem_univ i)
private theorem strict {k : ℕ} {h g : Fin (k+1)} (lt : h<g) : cost (early g)<cost (early h) := by
  unfold cost; apply Finset.sum_lt_sum
  · intro i _; simp only [early,Finset.mem_filter,Finset.mem_univ,true_and]; split_ifs <;> omega
  · let i : Fin k := ⟨h.val,lt_of_lt_of_le lt (Nat.le_of_lt_succ g.isLt)⟩
    refine ⟨i,Finset.mem_univ _,?_⟩; simp only [early,Finset.mem_filter,Finset.mem_univ,true_and]; change (if g.val+1<h.val+2 then _ else _) < (if h.val+1<h.val+2 then _ else _); split_ifs <;> omega
private theorem cover {k : ℕ} (hk : 0<k) (b : Bool) (a : Finset (Fin k)) : ∃ h : Fin (k+1), score b (early h)≤score b a := by
  classical
  let c := (score b a).1
  have cpos : 0<c := by let i : Fin k := ⟨0,hk⟩; rw [show c=Finset.univ.sup (exponent a) from fst b a]; exact (ep a i).trans_le (Finset.le_sup (Finset.mem_univ i))
  have cle : c≤k+1 := by rw [show c=Finset.univ.sup (exponent a) from fst b a]; apply Finset.sup_le; intro i _; unfold exponent; have := i.isLt; split <;> omega
  let h : Fin (k+1) := ⟨c-1,by omega⟩
  have val : h.val+1=c := by dsimp [h]; omega
  refine ⟨h,⟨(first hk b h).le.trans val.le,?_⟩⟩; simp only [snd,cost]
  apply Finset.sum_le_sum; intro i _; by_cases hi : i∈a
  · simp [hi]; split <;> omega
  · have hl : exponent a i≤c := (Finset.le_sup (Finset.mem_univ i)).trans (fst b a).ge
    simp [exponent,hi] at hl; simp [early,hi,val,not_lt.mpr hl]
private theorem anti {k : ℕ} (hk : 0<k) (b : Bool) {h g : Fin (k+1)} (le : score b (early h)≤score b (early g)) : h=g := by
  have L := le.1; have C := le.2; simp only [first hk] at L; simp only [snd] at C
  by_contra ne; have lt : h<g := by apply Fin.lt_iff_val_lt_val.mpr; have := Fin.val_ne_of_ne ne; omega
  exact (not_lt_of_ge C) (strict lt)
private theorem minimal {k : ℕ} (hk : 0<k) (b : Bool) {h : Fin (k+1)} {a : Finset (Fin k)} (le : score b a≤score b (early h)) : score b (early h)≤score b a := by
  obtain ⟨g,hg⟩ := cover hk b a; exact (anti hk b (hg.trans le)) ▸ hg

theorem solution (k : ℕ) (hk : 0<k) :
    (∀ (b : Bool) (a : Finset (Fin k)), StarQuotient.star k b = StarQuotient.delta (StarQuotient.x k b)*StarQuotient.center b a + ∑ i,StarQuotient.delta (StarQuotient.y b i)*StarQuotient.leaf b a i) ∧
    (StarQuotient.frontier k).card=(k+1)^2 := by
  classical
  refine ⟨formal,?_⟩
  let F := fun t : Fin (k+1) × Fin (k+1) => scores (early t.1,early t.2)
  have eq : frontier k=Finset.univ.image F := by
    ext v; constructor
    · intro hv; obtain ⟨mem,lo⟩ := Finset.mem_filter.mp hv
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨h,hh⟩ := cover hk false a; obtain ⟨g,hg⟩ := cover hk true b
      have H : F (h,g)≤scores (a,b) := ⟨hh,hg⟩
      exact Finset.mem_image.mpr ⟨(h,g),Finset.mem_univ _,le_antisymm H (lo (early h,early g) H)⟩
    · rintro hv; obtain ⟨⟨h,g⟩,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(early h,early g),Finset.mem_univ _,rfl⟩,fun a ha => ⟨minimal hk false ha.1,minimal hk true ha.2⟩⟩
  have inj : Function.Injective F := by intro h g he; exact Prod.ext (anti hk false he.le.1) (anti hk true he.le.2)
  rw [eq,Finset.card_image_of_injective _ inj]; simp [pow_two]
