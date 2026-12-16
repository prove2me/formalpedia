-- Prove2me | solution 1 for P11ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:16:12.488731+00:00
-- url     : https://prove2.me/submissions/f7a27002-2af1-4bf7-8970-aed3f90ca8d1

module
public import Definitions.hex_a2.hex_91.Def_P11AResult
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
open Finset Polynomial

set_option Elab.async false
set_option maxHeartbeats 550000
noncomputable section
namespace OddOrder
open GCDMonoid
private def intersect (a b : Entry) : Entry := (min a.1 b.1,Nat.gcd a.2 b.2)
private def layers (a : Entry) := a.2.divisors ×ˢ range (2^a.1)
private def covered (t : Finset Entry) := t.biUnion layers
private def count (s : Finset Entry) := ∑ p ∈ s, Nat.totient p.1
private def valid (t : Finset Entry) := ∀ e ∈ t, Odd e.2
private theorem layerMeet {a b : Entry} (ha : Odd a.2) (hb : Odd b.2) :
    layers (intersect a b) = layers a ∩ layers b := by
  ext ⟨d,j⟩
  have hg := Nat.gcd_pos_of_pos_right a.2 hb.pos
  simp only [intersect,layers,mem_product,mem_inter,Nat.mem_divisors,Nat.dvd_gcd_iff,
    mem_range,hg.ne',ha.pos.ne',hb.pos.ne',ne_eq,not_false_eq_true,and_true]
  rcases le_total a.1 b.1 with h|h
  · rw [min_eq_left h]
    have l := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact ⟨fun ⟨⟨u,v⟩,w⟩ => ⟨⟨u,w⟩,v,lt_of_lt_of_le w l⟩,fun ⟨⟨u,w⟩,v,_⟩ => ⟨⟨u,v⟩,w⟩⟩
  · rw [min_eq_right h]
    have l := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact ⟨fun ⟨⟨u,v⟩,w⟩ => ⟨⟨u,lt_of_lt_of_le w l⟩,v,w⟩,fun ⟨⟨u,_⟩,v,w⟩ => ⟨⟨u,v⟩,w⟩⟩

private theorem coveredMeet (t : Finset Entry) (a : Entry) (ht : valid t) (ha : Odd a.2) :
    covered (t.image (intersect a)) = layers a ∩ covered t := by
  ext z
  constructor
  · intro h
    obtain ⟨e,he,v⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    rw [layerMeet ha (ht b hb)] at v
    exact mem_inter.mpr ⟨(mem_inter.mp v).1,mem_biUnion.mpr ⟨b,hb,(mem_inter.mp v).2⟩⟩
  · intro h
    obtain ⟨u,v⟩ := mem_inter.mp h
    obtain ⟨b,hb,hz⟩ := mem_biUnion.mp v
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (intersect a) hb,by
      rw [layerMeet ha (ht b hb)];exact mem_inter.mpr ⟨u,hz⟩⟩

private theorem weightEq (t : Finset Entry) (ht : valid t) : count (covered t) = weight t := by
  have mapsto : ∀ z ∈ covered t, z.1 ∈ t.biUnion (fun e => e.2.divisors) := by
    intro z hz
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨e,he,(mem_product.mp h).1⟩
  unfold count weight
  rw [←sum_fiberwise_of_maps_to (g:=Prod.fst) mapsto]
  apply sum_congr rfl
  intro d hd
  let A := t.filter (fun e => d ∣ e.2)
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hd
  obtain ⟨b,hb,hmax⟩ := A.exists_mem_eq_sup ⟨e,mem_filter.mpr ⟨he,(Nat.mem_divisors.mp h).1⟩⟩ Prod.fst
  let S := (covered t).filter fun z => z.1=d
  have eq : S = ({d} : Finset ℕ) ×ˢ range (2^b.1) := by
    ext z;constructor
    · intro v
      obtain ⟨hz,r⟩ := mem_filter.mp v
      obtain ⟨a,ha,l⟩ := mem_biUnion.mp hz
      obtain ⟨v1,v2⟩ := mem_product.mp l
      have mem : a ∈ A := mem_filter.mpr ⟨ha, r ▸ (Nat.mem_divisors.mp v1).1⟩
      have m := le_sup (f:=Prod.fst) mem
      rw [hmax] at m
      exact mem_product.mpr ⟨mem_singleton.mpr r,mem_range.mpr (lt_of_lt_of_le (mem_range.mp v2)
        (Nat.pow_le_pow_right (by decide : 0<2) m))⟩
    · intro v
      obtain ⟨h1,h2⟩ := mem_product.mp v
      have r := mem_singleton.mp h1
      obtain ⟨bt,u⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,bt,mem_product.mpr ⟨?_,h2⟩⟩,r⟩
      rw [r];exact Nat.mem_divisors.mpr ⟨u,(ht _ bt).pos.ne'⟩
  change (∑ z ∈ S, Nat.totient z.1) = Nat.totient d * 2^(A.sup Prod.fst)
  rw [eq,hmax,sum_product];simp [mul_comm]

private theorem layerCount (a : Entry) : count (layers a) = exponent a := by
  unfold count layers exponent
  rw [sum_product];simp [← Finset.mul_sum,Nat.sum_totient]

private theorem exponentMeet {a b : Entry} (ha : Odd a.2) (hb : Odd b.2) :
    exponent (intersect a b) = Nat.gcd (exponent a) (exponent b) := by
  have aux (m n u v : ℕ) (h : m ≤ n) (p : Odd u) :
      Nat.gcd (2^m*u) (2^n*v) = 2^m * Nat.gcd u v := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_assoc,Nat.gcd_mul_left,Nat.gcd_comm u,
      ((Nat.coprime_two_left.mpr p).pow_left j).gcd_mul_left_cancel,Nat.gcd_comm v]
  unfold exponent intersect;simp only
  rcases le_total a.1 b.1 with h|h
  · rw [min_eq_left h,aux _ _ _ _ h ha]
  · rw [min_eq_right h,Nat.gcd_comm (2^a.1*a.2),aux _ _ _ _ h hb,Nat.gcd_comm]

private theorem euclid (p : P) (m n : ℕ) :
    p ∣ X^(Nat.gcd m n)-1 ↔ p ∣ X^m-1 ∧ p ∣ X^n-1 := by
  induction m,n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n _ ih =>
    rw [Nat.gcd_rec,ih]
    have step (hm : p ∣ X^m-1) (i : ℕ) :
        p ∣ X^(n%m + m*i)-1 ↔ p ∣ X^(n%m)-1 := by
      induction i with
      | zero => simp
      | succ i hi =>
        rw [show n%m+m*(i+1)=m+(n%m+m*i) by ring,pow_add,
          show (X^m : P) * X^(n%m+m*i)-1 = (X^m-1)*X^(n%m+m*i)+(X^(n%m+m*i)-1) by ring,
          dvd_add_right (dvd_mul_of_dvd_left hm _),hi]
    have go (hm : p ∣ X^m-1) := step hm (n/m)
    simp only [Nat.mod_add_div] at go
    exact ⟨fun ⟨h,k⟩ => ⟨k,(go k).mpr h⟩,fun ⟨h,k⟩ => ⟨(go h).mp k,h⟩⟩

private theorem greatest (a b : Entry) (ha : Odd a.2) (hb : Odd b.2) (p : P) :
    p ∣ factor (intersect a b) ↔ p ∣ factor a ∧ p ∣ factor b := by
  unfold factor;rw [exponentMeet ha hb,euclid]

private theorem degree (a : Entry) : (factor a).natDegree = exponent a := by
  simpa [factor] using (natDegree_X_pow_sub_C (n:=exponent a) (r:=(1:ZMod 2)))
private theorem nz (t : Finset Entry) (h : valid t) : t.lcm factor ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro a ha e
  have u := degree a
  have p : 0 < exponent a := Nat.mul_pos (Nat.pow_pos (by decide)) (h _ ha).pos
  rw [e,natDegree_zero] at u;omega

/-- A meet with a finite join, proved directly by divisibility and cancellation. -/
private theorem distribute (t : Finset Entry) (a : Entry) (h : valid t) (ha : Odd a.2) :
    Associated ((t.image (intersect a)).lcm factor) (GCDMonoid.gcd (factor a) (t.lcm factor)) := by
  let L := (t.image (intersect a)).lcm factor
  let G := GCDMonoid.gcd (factor a) (t.lcm factor)
  apply associated_of_dvd_dvd
  · apply Finset.lcm_dvd;intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨m,n⟩ := (greatest a b ha (h _ hb) _).mp dvd_rfl
    exact dvd_gcd m (n.trans (Finset.dvd_lcm hb))
  · obtain ⟨r,hr⟩ := (gcd_dvd_right (factor a) (t.lcm factor))
    have rn : r ≠ 0 := fun e => nz t h (by rw [hr,e,mul_zero])
    refine (mul_dvd_mul_iff_right rn).mp ?_
    rw [←hr];apply Finset.lcm_dvd;intro b hb
    have d : factor b ∣ factor a * r := (Finset.dvd_lcm (f:=factor) hb).trans
      (by rw [hr];exact mul_dvd_mul (gcd_dvd_left ..) dvd_rfl)
    have m : GCDMonoid.gcd (factor b) (factor a) ∣ factor (intersect a b) :=
      (greatest a b ha (h _ hb) _).mpr ⟨gcd_dvd_right ..,gcd_dvd_left ..⟩
    exact (dvd_gcd_mul_of_dvd_mul d).trans
      (mul_dvd_mul (m.trans (Finset.dvd_lcm (mem_image_of_mem _ hb))) dvd_rfl)

private theorem degrees (n : ℕ) : ∀ t : Finset Entry, t.card = n → valid t →
    (t.lcm factor).natDegree = count (covered t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu hv
    rcases u.eq_empty_or_nonempty with e|ne
    · subst u;simp [covered,count]
    obtain ⟨a,ha0⟩ := ne
    obtain ⟨t,hat,eq⟩ : ∃ t, a ∉ t ∧ u = insert a t :=
      ⟨u.erase a,notMem_erase _ _,(insert_erase ha0).symm⟩
    subst u
    have ha := hv a (mem_insert_self ..)
    have ht : valid t := fun b hb => hv b (mem_insert_of_mem hb)
    have hs : valid (t.image (intersect a)) := by
      intro e he;obtain ⟨b,_,rfl⟩ := mem_image.mp he
      exact ha.of_dvd_nat (Nat.gcd_dvd_left ..)
    rw [card_insert_of_notMem hat] at hu
    have h1 := ih t.card (by omega) t rfl ht
    have h2 := ih _ (lt_of_le_of_lt card_image_le (by omega : t.card<n)) (t.image (intersect a)) rfl hs
    rw [coveredMeet _ _ ht ha] at h2
    have prod : Associated (((t.image (intersect a)).lcm factor) * ((insert a t).lcm factor))
        (factor a * t.lcm factor) := by
      rw [Finset.lcm_insert]
      have D := distribute t a ht ha
      exact (associated_of_dvd_dvd (mul_dvd_mul D.dvd dvd_rfl)
        (mul_dvd_mul D.symm.dvd dvd_rfl)).trans (gcd_mul_lcm ..)
    have nn : factor a ≠ 0 := (Finset.lcm_ne_zero_iff.mp (nz _ hv)) _ (mem_insert_self ..)
    have eq := le_antisymm (natDegree_le_of_dvd prod.dvd (mul_ne_zero nn (nz _ ht)))
      (natDegree_le_of_dvd prod.symm.dvd (mul_ne_zero (nz _ hs) (nz _ hv)))
    rw [natDegree_mul (nz _ hs) (nz _ hv),natDegree_mul nn (nz _ ht),h1,h2,degree] at eq
    have e : covered (insert a t) = layers a ∪ covered t := by ext;simp [covered]
    rw [e]
    have union : count (layers a ∪ covered t) + count (layers a ∩ covered t) =
        count (layers a) + count (covered t) := sum_union_inter
    rw [layerCount] at union;omega
end OddOrder
open OddOrder
theorem solution : ∀ t : Finset OddOrder.Entry, (∀ e ∈ t, Odd e.2) → OddOrder.Threshold t := by
  intro t h
  have n := nz t h
  have d := (degrees _ _ rfl h).trans (weightEq t h)
  refine ⟨⟨_,n,fun _ ht => Finset.dvd_lcm ht,d⟩,?_⟩
  intro p hp
  refine ⟨fun miss => ?_,fun eq _ _ => eq ▸ dvd_zero _⟩
  by_contra ne
  have u := natDegree_le_of_dvd (Finset.lcm_dvd miss) ne
  omega
end
