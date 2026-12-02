-- Prove2me | solution 1 for FiveTernaryBoxes.exact_unrestricted_ten_dimensional_maximum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T15:17:11.544757+00:00
-- url     : https://prove2.me/submissions/3c61a38e-3879-4144-a8db-b131c57e16ce

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace P0901

abbrev Label := Fin 5
abbrev Symbol := Fin 3
abbrev Column := Label → Symbol
abbrev Word (d : ℕ) := Fin d → Symbol
abbrev Layout (d : ℕ) := Fin d → Column

def fiber (c : Column) (x : Symbol) : Finset Label := Finset.univ.filter fun v => c v=x

def balanced (c : Column) : Prop := ∃ x : Symbol, (fiber c x).card=1 ∧
  ∀ y : Symbol, y≠x → (fiber c y).card=2

instance (c : Column) : Decidable (balanced c) := inferInstanceAs (Decidable (∃ x : Symbol,
  (fiber c x).card=1 ∧ ∀ y : Symbol, y≠x → (fiber c y).card=2))

def fits {d : ℕ} (c : Layout d) (x : Word d) (v : Label) : Prop := ∀ j : Fin d,x j≠c j v
instance {d : ℕ} (c : Layout d) (x : Word d) (v : Label) : Decidable (fits c x v) :=
  inferInstanceAs (Decidable (∀ j : Fin d,x j≠c j v))

def covered {d : ℕ} (c : Layout d) : Finset (Word d) := Finset.univ.filter fun x => ∃ v, fits c x v

def overlap {d : ℕ} (c : Layout d) (T : Finset Label) : Finset (Word d) :=
  Finset.univ.filter fun x => ∀ v∈T,fits c x v

def bound (d : ℕ) : ℕ := 5*2^d-(10+2*(d%5))*2^(d/5)

end P0901
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace P0901

private def subs (j : ℕ) : Finset (Finset Label) := Finset.univ.powersetCard j
private def allowed (c : Column) (T : Finset Label) : Finset Symbol :=
  Finset.univ.filter fun x => ∀ v∈T,x≠c v
private def agree (c : Column) (A : Finset Label) : Prop := ∀ v∈A,∀ w∈A,c v=c w
private instance (c : Column) (A : Finset Label) : Decidable (agree c A) :=
  inferInstanceAs (Decidable (∀ v∈A,∀ w∈A,c v=c w))
private def compatibles (c : Column) : Finset (Finset Label) := (subs 3).filter fun T => (allowed c T).card≠0
private def inside (T : Finset Label) : Finset (Finset Label) := (subs 2).filter fun A => A⊆T

private theorem nParts : (subs 1).card=5 ∧ (subs 2).card=10 ∧ (subs 3).card=10 := by decide
private theorem singleAllowed : ∀ c : Column, ∀ A∈subs 1,(allowed c A).card=2 := by decide
private theorem pairAllowed : ∀ c : Column, ∀ A∈subs 2,
    (allowed c A).card=(if agree c A then 2 else 1) := by decide
private def times {d : ℕ} (c : Layout d) (A : Finset Label) : ℕ :=
  (Finset.univ.filter fun j : Fin d => agree (c j) A).card
private def N {d : ℕ} (c : Layout d) (k : ℕ) : ℕ := ∑ A∈subs k,(overlap c A).card

private theorem card_ite {α : Type*} (A : Finset α) (p : α→Prop) [DecidablePred p] :
    (A.filter p).card=∑ x∈A,if p x then (1:ℕ) else 0 := by simp [←Finset.sum_filter]

private theorem product {d : ℕ} (c : Layout d) (A : Finset Label) :
    (overlap c A).card = ∏ j, (allowed (c j) A).card := by
  rw [←Fintype.card_piFinset (fun j => allowed (c j) A)]
  congr 1
  ext x
  have l : x∈overlap c A ↔ ∀ v∈A,∀ j,x j≠c j v := by
    unfold overlap
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩⟩
  have r : x∈Fintype.piFinset (fun j => allowed (c j) A) ↔ ∀ j,∀ v∈A,x j≠c j v := by
    simp [Fintype.mem_piFinset,allowed]
  rw [l,r]
  exact ⟨fun H j v hv => H v hv j,fun H v hv j => H j v hv⟩

private theorem nOne {d : ℕ} (c : Layout d) : N c 1=5*2^d := by
  unfold N
  have f (A : Finset Label) (h : A∈subs 1) : (overlap c A).card=2^d := by
    rw [product]
    simp [singleAllowed _ A h]
  rw [Finset.sum_congr rfl f,Finset.sum_const,nsmul_eq_mul,nParts.1]
  norm_num

private theorem pairValue {d : ℕ} (c : Layout d) {A : Finset Label} (h : A∈subs 2) :
    (overlap c A).card=2^(times c A) := by
  rw [product]
  simp only [pairAllowed _ A h]
  rw [Finset.prod_ite]
  simp [times]
private theorem tripleNonzero {d : ℕ} (c : Layout d) {T : Finset Label}
    (h : (overlap c T).card≠0) (j : Fin d) : (allowed (c j) T).card≠0 := by
  intro e
  exact h ((product c T).trans (Finset.prod_eq_zero (Finset.mem_univ j) e))

private def boxesAt {d : ℕ} (c : Layout d) (x : Word d) : Finset Label := Finset.univ.filter (fits c x)

private theorem counted {d : ℕ} (c : Layout d) (k : ℕ) : N c k=∑ x : Word d,(boxesAt c x).card.choose k := by
  unfold N overlap
  simp only [card_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [←card_ite,←Finset.card_powersetCard]
  congr 1
  ext T
  simp only [subs,boxesAt,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨h,H⟩
    exact ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,H v hv⟩,h⟩
  · rintro ⟨H,h⟩
    exact ⟨h,fun v hv => (Finset.mem_filter.mp (H hv)).2⟩

private theorem coverCount {d : ℕ} (c : Layout d) :
    (covered c).card=∑ x : Word d, if 0<(boxesAt c x).card then 1 else 0 := by
  unfold covered
  rw [card_ite]
  apply Finset.sum_congr rfl
  intro x _
  have e : (∃ v,fits c x v) ↔ 0<(boxesAt c x).card := by simp [Finset.card_pos,boxesAt,Finset.Nonempty]
  simp [e]

private theorem bonferroni {d : ℕ} (c : Layout d) :
    ((covered c).card:ℤ)≤(N c 1:ℤ)-(N c 2:ℤ)+(N c 3:ℤ) := by
  rw [coverCount,counted,counted,counted]
  push_cast
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have n : (boxesAt c x).card≤5 := by simpa using (boxesAt c x).card_le_univ
  generalize (boxesAt c x).card = k at n ⊢
  interval_cases k <;> decide

private theorem twoExact {d : ℕ} (c : Layout d) (h : ∀ T∈subs 3,(overlap c T).card=0) :
    ((covered c).card:ℤ)=(N c 1:ℤ)-(N c 2:ℤ) := by
  rw [coverCount,counted,counted]
  push_cast
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have n : (boxesAt c x).card≤2 := by
    by_contra! e
    obtain ⟨T,sub,cr⟩ := Finset.exists_subset_card_eq (show 3≤(boxesAt c x).card by omega)
    have ht : T∈subs 3 := by simp [subs,cr]
    have mx : x∈overlap c T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v hv => ?_⟩
      exact (Finset.mem_filter.mp (sub hv)).2
    exact (Finset.card_pos.mpr ⟨x,mx⟩).ne' (h T ht)
  generalize (boxesAt c x).card = k at n ⊢
  interval_cases k <;> decide
private def cycle (j v : Fin 5) : Symbol :=
  let δ := (v.val+5-j.val)%5
  if δ=0 then 2 else if δ=1 ∨ δ=4 then 0 else 1

private theorem monoCol : ∀ c : Column, ((subs 3).filter (agree c)).card + 4 ≤ 2 * ((subs 2).filter (agree c)).card := by decide
private theorem geom : ∀ c : Column, ∀ T∈subs 3, (inside T).card=3 ∧ ((allowed c T).card≠0 →
    ((allowed c T).card=(if agree c T then 2 else 1)) ∧
    ((inside T).filter (agree c)).card = 1 + 2*(if agree c T then 1 else 0)) := by decide
private theorem smallOverlap : ∀ X : Finset Label, ∀ A∈subs 2, ∀ B∈subs 2, A≠B →
    (if 0<X.card then 1 else 0)+(if A⊆X then 1 else 0)+(if B⊆X then 1 else 0)≤X.card := by decide
private lemma sumTimes (c : Layout 10) (Q : Finset (Finset Label)) :
    (∑A∈Q,times c A)=∑j,(Q.filter (agree (c j))).card := by
  simp only [times,card_ite]; rw [Finset.sum_comm]
private lemma overlapAs (c : Layout 10) (A : Finset Label) : (overlap c A).card =
    ∑ x : Word 10, if A⊆boxesAt c x then 1 else 0 := by
  unfold overlap; rw [card_ite]; apply Finset.sum_congr rfl; intro x _
  congr 1; apply propext
  exact ⟨fun h v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h v hv⟩,
    fun h v hv => (Finset.mem_filter.mp (h hv)).2⟩
private lemma twoEdges (c : Layout 10) {A B : Finset Label} (ha : A∈subs 2) (hb : B∈subs 2) (ab : A≠B) :
    (covered c).card+2^(times c A)+2^(times c B) ≤ 5120 := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun (x : Word 10) _ => smallOverlap (boxesAt c x) A ha B hb ab)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←coverCount,←overlapAs,←overlapAs,pairValue c ha,pairValue c hb] at bound
  have ones := counted c 1; simp only [Nat.choose_one_right,nOne] at ones
  omega
private lemma positiveTriple (c : Layout 10) {T : Finset Label} (ht : T∈subs 3) (hn : (overlap c T).card≠0) :
    (overlap c T).card=2^(times c T) ∧ (∑A∈inside T,times c A)=10+2*times c T := by
  have fact (j : Fin 10) := (geom (c j) T ht).2 (tripleNonzero c hn j)
  constructor
  · rw [product]; simp_rw [fun j => (fact j).1]; rw [Finset.prod_ite]; simp [times]
  · rw [sumTimes]; simp_rw [fun j => (fact j).2]; rw [Finset.sum_add_distrib,←Finset.mul_sum,←card_ite]; simp [times]
private def excess (t : ℕ) := 2^t - 2*t
private lemma pointNum : ∀ i : Fin 11,
    2^i.val=2*i.val+excess i.val ∧ 6*i.val ≤ excess i.val + 16 := by decide
private lemma colSum (c : Layout 10) : (∑T∈subs 3,times c T)+40 ≤ 2*(∑A∈subs 2,times c A) := by
  rw [sumTimes,sumTimes]; have h := Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin 10) _ => monoCol (c j)); simpa [Finset.sum_add_distrib,←Finset.mul_sum] using h
private lemma injectionInside {T : Finset Label} : inside T ⊆ subs 2 := Finset.filter_subset _ _
private lemma timeMax (c : Layout 10) (A : Finset Label) : times c A ≤ 10 := (Finset.card_filter_le _ _).trans (by simp)
private lemma score (c : Layout 10) : N c 2 = 2*(∑A∈subs 2,times c A)+∑A∈subs 2,excess (times c A) := by
  unfold N; rw [Finset.sum_congr rfl (fun A hA => (pairValue c hA).trans (pointNum ⟨_,Nat.lt_succ_of_le (timeMax c A)⟩).1),Finset.sum_add_distrib,←Finset.mul_sum]
private lemma maximumTen (c : Layout 10) : (covered c).card ≤ 5080 := by
  have pairScore := score c; have mass := colSum c; have bon := bonferroni c
  rw [nOne] at bon; norm_num at bon
  by_cases hpos : ∃ T∈subs 3,(overlap c T).card≠0
  · obtain ⟨T,ht,hn⟩ := hpos
    have tc := (positiveTriple c ht hn).2
    have three := (geom (c 0) T ht).1
    by_cases big : ∃ A∈subs 2, 5≤times c A
    · obtain ⟨A,ha,big⟩ := big
      have other : ∃ B∈subs 2, B≠A := by
        by_contra! h
        have sub : subs 2 ⊆ {A} := fun a ha => by simpa using h a ha
        have := Finset.card_le_card sub; simp [nParts.2.1] at this
      by_cases huge : 6≤times c A
      · obtain ⟨B,hb,bne⟩ := other
        have g := twoEdges c ha hb bne.symm
        have p := Nat.pow_le_pow_right (show 0 < 2 by decide) huge
        have g' : (covered c).card+2^(times c A) ≤ 5120 := (Nat.le_add_right _ _).trans g
        norm_num at p; omega
      · have second : ∃ B∈inside T, B≠A ∧ 3≤times c B := by
          by_contra! h
          have lim (B) (hb:B∈inside T) : times c B ≤ 2+(if B=A then 3 else 0) := by
            by_cases eq : B=A; · subst B; simp; omega
            · simp [eq]; have := h B hb eq; omega
          have agg := Finset.sum_le_sum lim; rw [Finset.sum_add_distrib] at agg
          simp [three,Finset.sum_ite_eq'] at agg; split_ifs at agg <;> omega
        obtain ⟨B,hb,bne,b3⟩ := second
        have g := twoEdges c ha (injectionInside hb) bne.symm
        have p := Nat.pow_le_pow_right (show 0 < 2 by decide) big
        have q := Nat.pow_le_pow_right (show 0 < 2 by decide) b3
        norm_num at p q; omega
    · push Not at big
      have triple (U) (hu:U∈subs 3) : (overlap c U).card ≤ 1+times c U := by
        by_cases nz : (overlap c U).card≠0
        · obtain ⟨v,w⟩ := positiveTriple c hu nz
          have card := (geom (c 0) U hu).1
          have b := Finset.sum_le_sum (s:=inside U) (fun A ha => Nat.le_of_lt_succ (big A (injectionInside ha)))
          simp [card] at b; have z : times c U≤1 := by omega
          rw [v]; generalize times c U = i at z ⊢; interval_cases i <;> decide
        · simp_all
      have n3 := Finset.sum_le_sum triple; rw [Finset.sum_add_distrib] at n3
      change N c 3 ≤ _ at n3; simp [nParts.2.2] at n3
      have ex := Finset.sum_le_sum (s:=inside T) (fun A _ => (pointNum ⟨_,Nat.lt_succ_of_le (timeMax c A)⟩).2)
      rw [←Finset.mul_sum,Finset.sum_add_distrib] at ex; simp [three] at ex
      have sub := Finset.sum_le_sum_of_subset (f:=fun A => excess (times c A)) (injectionInside (T:=T)); omega
  · push Not at hpos; have z := twoExact c hpos; rw [nOne] at z; norm_num at z; omega

private def witness : Layout 10 := fun j => cycle ⟨j.val%5,Nat.mod_lt _ (by decide)⟩
private theorem witnessTimes : ∀ A∈subs 2, times witness A=2 := by decide
private theorem witnessKill : ∀ T∈subs 3, ∃ j : Fin 10,(allowed (witness j) T).card=0 := by decide
private lemma witnessCount : (covered witness).card=5080 := by
  have z := twoExact witness (fun T ht => by obtain ⟨j,hj⟩ := witnessKill T ht; exact (product witness T).trans (Finset.prod_eq_zero (Finset.mem_univ _) hj))
  have p : N witness 2=40 := by
    unfold N; rw [Finset.sum_congr rfl (fun A ha => (pairValue witness ha).trans (congrArg ((2:ℕ)^·) (witnessTimes A ha)))]; simp [nParts.2.1]
  rw [nOne,p] at z; omega
end P0901

theorem solution : IsGreatest {n : ℕ | ∃ c : Fin 10 → Fin 5 → Fin 3,
    (Finset.univ.filter (fun x : Fin 10 → Fin 3 => ∃ v : Fin 5, ∀ j, x j ≠ c j v)).card = n} 5080 := by
  refine ⟨⟨P0901.witness,P0901.witnessCount⟩,?_⟩
  rintro n ⟨c,rfl⟩; exact P0901.maximumTen c
