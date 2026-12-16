-- Prove2me | solution 1 for P10SparseTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:14:36.946871+00:00
-- url     : https://prove2.me/submissions/8e3003c6-d567-467d-8c15-597bddf1922b

module
public import Definitions.hex_84.hex_e4.Def_P10SparseResult
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Combinatorics.Colex
public import Mathlib.Tactic.Linarith
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace SparseBDD
open Finset
variable {n m s : ℕ}
private theorem bin (S : Term n) : code S = ∑ i ∈ S.image Fin.val, 2^i := by
  rw [sum_image Fin.val_injective.injOn];rfl
private theorem binary : Function.Injective (code (n:=n)) := by
  intro A B h;rw [bin,bin] at h
  exact image_injective Fin.val_injective (geomSum_injective (n:=2) le_rfl h)
private theorem small (S : Term n) : code S < 2^n := by
  rw [bin];apply Nat.geomSum_lt (by decide)
  intro i h;obtain ⟨j,_,rfl⟩ := mem_image.mp h;exact j.isLt
private theorem lower (b : ℕ) : 2^b < (4*(b+1)).lcmUpto := by
  have est : 4*(b+1)+1 < 2^(b+3) := by
    induction b with
    | zero => decide
    | succ b ih => rw [show b+1+3 = (b+3)+1 by omega,pow_succ];omega
  by_contra! le
  have h := Chebyshev.two_pow_le_mul_lcmUpto (4*(b+1))
  have a := lt_of_le_of_lt (h.trans (Nat.mul_le_mul_left _ le))
    (Nat.mul_lt_mul_of_pos_right est (show 0 < 2^b by positivity))
  rw [←pow_add] at a
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) a

private theorem separate (A : Support n) (k) (h : A.card≤k) :
    ∃ p, 1 ≤ p ∧ p ≤ cap n k ∧ Set.InjOn (fun S : Term n => (code S : ZMod p)) (A : Set (Term n)) := by
  let pair := A ×ˢ A
  let d : Term n × Term n → ℕ := fun z => if code z.1 < code z.2 then code z.2-code z.1 else 1
  have pos : 0 < ∏ z ∈ pair, d z := by
    apply prod_pos;intro z _;unfold d;split <;> omega
  have bound : (∏ z ∈ pair, d z) ≤ 2^(n*(k*k)) := by
    calc
      _ ≤ ∏ _z ∈ pair, (2:ℕ)^n := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _);intro z _
        have := small z.2;unfold d;split <;> omega
      _ = 2^(n*(A.card*A.card)) := by rw [prod_const,←pow_mul,card_product]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h))
  by_contra! no
  have div : (cap n k).lcmUpto ∣ ∏ z ∈ pair, d z := by
    apply Finset.lcm_dvd
    intro p hp
    have bad := no p (mem_Icc.mp hp).1 (mem_Icc.mp hp).2
    unfold Set.InjOn at bad
    push Not at bad
    obtain ⟨a,ha,b,hb,eq,ne⟩ := bad
    have mod := (ZMod.natCast_eq_natCast_iff _ _ p).mp eq
    have unequal : code a ≠ code b := fun e => ne (binary e)
    rcases lt_or_gt_of_ne unequal with lt|gt
    · apply dvd_trans _ (dvd_prod_of_mem d (show (a,b) ∈ pair from mem_product.mpr ⟨ha,hb⟩))
      simpa [d,lt] using (Nat.modEq_iff_dvd' lt.le).mp mod
    · apply dvd_trans _ (dvd_prod_of_mem d (show (b,a) ∈ pair from mem_product.mpr ⟨hb,ha⟩))
      simpa [d,gt] using (Nat.modEq_iff_dvd' gt.le).mp mod.symm
  exact not_lt_of_ge ((Nat.le_of_dvd pos div).trans bound) (lower _)

private theorem plus (x : F) : x+x=0 := (show ∀ y : ZMod 2, y+y=0 by decide) x
private theorem xorSum (A B : Support n) (w : Term n → F) :
    (∑ S ∈ symmDiff A B, w S) = (∑ S ∈ A, w S) + ∑ S ∈ B, w S := by
  rw [Finset.symmDiff_def,sum_union (by
    apply disjoint_left.mpr;intro S a b;exact (mem_sdiff.mp a).2 (mem_sdiff.mp b).1)]
  have l := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=B))
  have r := sum_sdiff (f:=w) (inter_subset_right (s₁:=A) (s₂:=B))
  rw [sdiff_inter_self_left] at l;rw [sdiff_inter_self_right] at r
  rw [←l,←r,add_add_add_comm,plus,add_zero]

private theorem support (D : Dag n s) : ∀ t j, ∀ A ∈ anfAt D t j, A ⊆ D.live j := by
  intro t;induction t with
  | zero => simp [anfAt]
  | succ t ih =>
    intro j;have ok := D.ok j;rw [anfAt];cases e : D.op j with
    | out b => cases b <;> simp
    | test i l r =>
      rw [e] at ok;obtain ⟨_,_,hi,hl,hr⟩ := ok
      intro A h
      rcases mem_symmDiff.mp h with a|a
      · exact (ih l A a.1).trans (hl.trans (erase_subset _ _))
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp a.1
        apply insert_subset hi
        rcases mem_symmDiff.mp hB with b|b
        · exact (ih l B b.1).trans (hl.trans (erase_subset _ _))
        · exact (ih r B b.1).trans (hr.trans (erase_subset _ _))

private theorem branch (D : Dag n s) (t) (i : Fin n) (l r : Fin s)
    (hl : i ∉ D.live l) (hr : i ∉ D.live r) (w v : Term n → F)
    (inserted : ∀ S, i ∉ S → w (insert i S) = v S) :
    let A := anfAt D t l
    let B := anfAt D t r
    (∑ S ∈ symmDiff A ((symmDiff A B).image (insert i)), w S) =
    (∑ S ∈ A, w S) + ((∑ S ∈ A, v S) + ∑ S ∈ B, v S) := by
  intro A B
  have free (S) (h : S ∈ symmDiff A B) : i ∉ S := by
    rcases mem_symmDiff.mp h with a|a
    · exact fun h => hl (support D t l _ a.1 h)
    · exact fun h => hr (support D t r _ a.1 h)
  have inj : Set.InjOn (insert i) (↑(symmDiff A B) : Set (Term n)) := by
    intro S hS T hT eq
    simpa [free S hS,free T hT] using congrArg (fun U : Term n => U.erase i) eq
  rw [xorSum,sum_image inj,←xorSum]
  exact congrArg (_+·) (sum_congr rfl (fun S h => inserted S (free S h)))

private def mono (x : X n) (S : Term n) : F := ∏ i ∈ S, if x i then 1 else 0
private def val (b : Bool) : F := if b then 1 else 0
private theorem truth (D : Dag n s) (x : X n) : ∀ t j,
    (∑ S ∈ anfAt D t j, mono x S) = val (readAt D x t j) := by
  intro t;induction t with
  | zero => simp [anfAt,readAt,val]
  | succ t ih =>
    intro j;have ok := D.ok j;rw [anfAt,readAt];cases e : D.op j with
    | out b => cases b <;> simp [mono,val]
    | test i l r =>
      rw [e] at ok;obtain ⟨_,_,_,hl,hr⟩ := ok
      have z := branch D t i l r (fun h => notMem_erase _ _ (hl h)) (fun h => notMem_erase _ _ (hr h))
        (mono x) (fun S => val (x i) * mono x S) (fun S h => prod_insert h)
      dsimp only at z ⊢;rw [z,←mul_sum,←mul_sum,ih,ih]
      cases b : x i <;> simp [val,←add_assoc,plus]

private def ind (p : ℕ) (r : ZMod p) (S : Term n) : F := if r=code S then 1 else 0
private theorem shifted (D : Dag n s) (p : ℕ) : ∀ t j r,
    (∑ S ∈ anfAt D t j, ind p r S) = slots D p t j r := by
  intro t;induction t with
  | zero => simp [anfAt,slots]
  | succ t ih =>
    intro j r;have ok := D.ok j;rw [anfAt,slots];cases e : D.op j with
    | out b =>
      cases b
      · simp
      · simp only [if_true,sum_singleton,ind,code,sum_empty,Nat.cast_zero]
    | test i l u =>
      rw [e] at ok;obtain ⟨_,_,_,hl,hu⟩ := ok
      have z := branch D t i l u (fun h => notMem_erase _ _ (hl h)) (fun h => notMem_erase _ _ (hu h))
        (ind p r) (ind p (r-2^i.val)) (by
          intro S hs;unfold ind code
          simp only [sum_insert hs,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,sub_eq_iff_eq_add'])
      dsimp only at z ⊢;rw [z,ih,ih,ih]
private theorem distinguishes (A : Support n) (a : A.Nonempty) :
    ∃ x, (∑ S ∈ A, mono x S) ≠ 0 := by
  obtain ⟨S,hS,hmin⟩ := exists_min_image A Finset.card a
  let x : X n := fun i => decide (i∈S)
  refine ⟨x,?_⟩
  rw [sum_eq_single_of_mem S hS]
  · have z : mono x S = 1 := prod_eq_one (fun i hi => if_pos (by simp [x,hi]))
    rw [z];exact one_ne_zero
  · intro T ht ne
    obtain ⟨i,hi,no⟩ := not_subset.mp (show ¬ T ⊆ S from fun sub => ne (eq_of_subset_of_card_le sub (hmin _ ht)))
    exact prod_eq_zero hi (if_neg (by simp [x,no]))
private theorem iffzero (a b : F) : a+b=0 ↔ a=b := (show ∀ a b : ZMod 2, a+b=0 ↔ a=b by decide) _ _
private theorem pit : PIT := by
  intro n s m D G k bound
  have eq : (∀ x, eval D x = eval G x) ↔ diff D G = ∅ := by
    have both (x) : eval D x = eval G x ↔ (∑ S ∈ diff D G, mono x S) = 0 := by
      unfold diff;rw [xorSum,truth,truth,iffzero];unfold eval
      cases readAt D x s D.root <;> cases readAt G x m G.root <;> simp [val]
    constructor
    · intro h;by_contra ne;obtain ⟨x,no⟩ := distinguishes _ (nonempty_iff_ne_empty.mpr ne)
      exact no ((both x).mp (h x))
    · intro e x;rw [both,e,sum_empty]
  have slot (p) (r : ZMod p) : slots D p s D.root r = slots G p m G.root r ↔
      (∑ S ∈ diff D G, ind p r S) = 0 := by unfold diff;rw [xorSum,shifted,shifted,iffzero]
  rw [eq];constructor
  · intro h;by_contra ne
    obtain ⟨p,lo,hi,inj⟩ := separate _ _ bound
    obtain ⟨S,hs⟩ := nonempty_iff_ne_empty.mpr ne
    have z := (slot p (code S)).mp (h p lo hi _)
    have off (T) (ht : T ∈ diff D G) (ne : T ≠ S) : ind p (code S) T = 0 := by
      unfold ind;exact if_neg (fun e => ne (inj ht hs e.symm))
    rw [sum_eq_single_of_mem S hs off] at z
    simpa [ind] using z
  · intro e p _ _ r;rw [slot,e,sum_empty]
end SparseBDD

theorem solution : SparseBDD.PIT := by
  exact SparseBDD.pit
