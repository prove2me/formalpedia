-- Prove2me | solution 1 for TwinWidthI.GridThm.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:33:29.958985+00:00
-- url     : https://prove2.me/submissions/1bc24528-968b-4e36-b925-9581c481579d

import Mathlib
import Definitions.hex_79.hex_d1.Def_TwinWidthI_GridThm_Setting
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical
namespace TGrid

abbrev RelN := ℕ → ℕ → Prop
def Grid (r k : ℕ) (E : RelN) : Prop :=
  ∃ x y : ℕ → ℕ → ℕ, (∀ i < r, ∀ j < k, E (x i j) (y i j)) ∧
    (∀ i < r, ∀ j < k, ∀ i' < r, ∀ j' < k, i < i' → x i j < x i' j') ∧
    (∀ i < r, ∀ j < k, ∀ i' < r, ∀ j' < k, j < j' → y i j < y i' j')

variable {r k : ℕ} {E F : RelN}

lemma Grid.mono (h : Grid r k E) (hEF : ∀ x y, E x y → F x y) : Grid r k F := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  exact ⟨x,y,fun i hi j hj => hEF _ _ (hx i hi j hj),ha,hb⟩

lemma Grid.flip (h : Grid r k E) : Grid k r (fun x y => E y x) := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  exact ⟨fun i j => y j i, fun i j => x j i, fun i hi j hj => hx j hj i hi,
    fun i hi j hj u hu v hv => hb j hj i hi v hv u hu,
    fun i hi j hj u hu v hv => ha j hj i hi v hv u hu⟩

lemma Grid.lift {f g : ℕ → ℕ} (h : Grid r k E) (hf : Monotone f) (hg : Monotone g)
    (hp : ∀ a b, E a b → ∃ x y, F x y ∧ f x = a ∧ g y = b) : Grid r k F := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  have : ∀ i j, ∃ a b, i < r → j < k → F a b ∧ f a = x i j ∧ g b = y i j := by
    intro i j
    by_cases p : i < r ∧ j < k
    · obtain ⟨a,b,H⟩ := hp _ _ (hx i p.1 j p.2)
      exact ⟨a,b,fun _ _ => H⟩
    · exact ⟨0,0,fun u v => (p ⟨u,v⟩).elim⟩
  choose a b hab using this
  refine ⟨a,b,fun i hi j hj => (hab i j hi hj).1,?_,?_⟩
  · intro i hi j hj u hu v hv lt
    apply hf.reflect_lt
    rw [(hab i j hi hj).2.1,(hab u v hu hv).2.1]
    exact ha i hi j hj u hu v hv lt
  · intro i hi j hj u hu v hv lt
    apply hg.reflect_lt
    rw [(hab i j hi hj).2.2,(hab u v hu hv).2.2]
    exact hb i hi j hj u hu v hv lt

def sub (E : RelN) (R C : Finset ℕ) : RelN := fun i j => i ∈ R ∧ j ∈ C ∧ E i j
def line (E : RelN) (i : ℕ) (C : Finset ℕ) := C.filter (E i)

variable {R C D : Finset ℕ}

lemma extend (hk : 0 < k) (h : Grid r k (sub E R C)) (a : ℕ)
    (hd : ∀ i ∈ R, ∃ y ∈ D, E i y)
    (hsep : ((∀ y ∈ C, y < a) ∧ (∀ y ∈ D, a ≤ y)) ∨
      ((∀ y ∈ D, y < a) ∧ (∀ y ∈ C, a ≤ y))) :
    Grid r (k+1) (sub E R (C ∪ D)) := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  have : ∀ i, ∃ z, i < r → z ∈ D ∧ E (x i 0) z := by
    intro i
    by_cases p : i < r
    · obtain ⟨z,hz⟩ := hd _ (hx i p 0 hk).1
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun q => (p q).elim⟩
  choose z hz using this
  have aux : ∀ p : ℕ → Prop, ∀ f : ℕ → ℕ, (∀ j < k+1, f j < k) →
      (∀ j < k+1, p j → f j = 0) →
      (∀ i < r, ∀ j < k+1, ∀ u < r, ∀ v < k+1, j < v →
        (if p j then z i else y i (f j)) < (if p v then z u else y u (f v))) →
      Grid r (k+1) (sub E R (C ∪ D)) := by
    intro p f hf hp hy
    refine ⟨fun i j => x i (f j),fun i j => if p j then z i else y i (f j),?_,
      fun i hi j hj u hu v hv => ha i hi _ (hf j hj) u hu _ (hf v hv),hy⟩
    intro i hi j hj
    have H := hx i hi _ (hf j hj)
    refine ⟨H.1,?_⟩
    dsimp only; split
    · rename_i h
      rw [hp j hj h]
      exact ⟨mem_union_right _ (hz i hi).1,(hz i hi).2⟩
    exact ⟨mem_union_left _ H.2.1,H.2.2⟩
  rcases hsep with ⟨l,s⟩|⟨l,s⟩
  · apply aux (· = k) (fun j => if j = k then 0 else j)
    · intro j hj
      split <;> omega
    · intro j _ hj; rw [if_pos hj]
    intro i hi j hj u hu v hv jv
    have hjk : j < k := by omega
    simp only [if_neg hjk.ne]
    by_cases e : v = k
    · rw [if_pos e]
      exact lt_of_lt_of_le (l _ (hx i hi j hjk).2.1) (s _ (hz u hu).1)
    rw [if_neg e, if_neg e]
    exact hb i hi j hjk u hu v (by omega) jv
  · apply aux (· = 0) (· - 1) (by intros; omega) (by intros; omega)
    intro i hi j hj u hu v hv jv
    rw [if_neg (show v ≠ 0 by omega)]
    by_cases e : j = 0
    · rw [if_pos e]
      exact lt_of_lt_of_le (l _ (hz i hi).1) (s _ (hx u hu (v-1) (by omega)).2.1)
    rw [if_neg e]
    exact hb i hi _ (by omega) u hu _ (by omega) (by omega)


def cost (E : RelN) (k : ℕ) (C : Finset ℕ) (i : ℕ) := (line E i C).card ^ 2 - 4 ^ k

lemma cost0 (h : ¬ Grid r 1 (sub E R C)) : ∑ i ∈ R, cost E 0 C i ≤ r * C.card ^ 2 := by
  let S := R.filter (fun i => (line E i C).Nonempty)
  have small : S.card ≤ r := by
    by_contra! H
    let x (i : ℕ) := if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else 0
    have aux : ∀ i, ∃ j, i < r → sub E R C (x i) j := by
      intro i
      by_cases hi : i < r
      · have hx : x i ∈ S := by
          unfold x
          rw [dif_pos (by omega)]
          exact orderEmbOfFin_mem _ _ _
        obtain ⟨h1,y,hy⟩ := mem_filter.mp hx
        exact ⟨y, fun _ => ⟨h1,mem_filter.mp hy⟩⟩
      exact ⟨0, fun u => (hi u).elim⟩
    choose y hy using aux
    apply h
    refine ⟨fun i _ => x i,fun i _ => y i,fun i hi _ _ => hy i hi,?_,by intros; omega⟩
    intro i hi j hj a ha b hb ia
    dsimp only [x]
    rw [dif_pos (by omega),dif_pos (by omega)]
    exact (S.orderEmbOfFin rfl).strictMono ia
  have eq : ∑ i ∈ S, cost E 0 C i = ∑ i ∈ R, cost E 0 C i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hh
    have : line E i C = ∅ := not_nonempty_iff_eq_empty.mp (fun t => hh (mem_filter.mpr ⟨hi,t⟩))
    simp [cost,this]
  rw [← eq]
  exact (sum_le_card_nsmul _ _ (C.card ^ 2) (fun i _ =>
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (card_filter_le _ _) _))).trans
      (by rw [smul_eq_mul]; gcongr)

lemma point (u v w a : ℕ) (hw : w ≤ u+v) :
    w^2 - (4*a) ≤ (u^2-4*a) + (v^2-4*a) +
      (if 0 < v then 2*(u^2-a) else 0) + (if 0 < u then 2*(v^2-a) else 0) := by
  have h : w^2 ≤ (u+v)^2 := Nat.pow_le_pow_left hw _
  rcases Nat.eq_zero_or_pos u with hu|hu
  · subst u; simp at h; omega
  rcases Nat.eq_zero_or_pos v with hv|hv
  · subst v; simp at h; omega
  rw [if_pos hv, if_pos hu]
  have : w^2 ≤ 2*u^2 + 2*v^2 := by rcases le_total u v with l|l <;> nlinarith [Nat.mul_le_mul_right (v-u) l, Nat.mul_le_mul_right (u-v) l, Nat.sub_add_cancel l]
  omega

lemma energy (r d k a : ℕ) (h : ¬ Grid r (k+1) (sub E R (Ico a (a+2^d)))) :
    ∑ i ∈ R, cost E k (Ico a (a+2^d)) i ≤ r * 2^k * (2^d)^2 := by
  induction d generalizing k a R with
  | zero =>
    have eq : ∑ i ∈ R, cost E k (Ico a (a+2^0)) i = 0 := by
      apply sum_eq_zero
      intro i _
      apply Nat.sub_eq_zero_of_le
      have h1 : #(line E i (Ico a (a+2^0))) ≤ 1 := (card_filter_le _ _).trans (by simp)
      exact (Nat.pow_le_pow_left h1 2).trans (by rw [one_pow]; exact Nat.one_le_pow _ _ (by decide))
    rw [eq]; omega
  | succ d ih =>
    cases k with
    | zero => simpa using cost0 h
    | succ k =>
      let L := Ico a (a+2^d)
      let D := Ico (a+2^d) (a+2^d+2^d)
      have e : Ico a (a+2^(d+1)) = L ∪ D := by
        unfold L D
        rw [Ico_union_Ico_eq_Ico (Nat.le_add_right ..) (Nat.le_add_right ..),pow_succ,mul_two,add_assoc]
      rw [e] at h ⊢
      let S (Y : Finset ℕ) := R.filter (fun i => 0 < (line E i Y).card)
      have p (Y : Finset ℕ) (i : ℕ) (hi : i ∈ S Y) : ∃ y ∈ Y, E i y := by
        obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hi).2
        exact ⟨y,mem_filter.mp hy⟩
      have l := ih (R:=R) (k+1) a (fun g => h (g.mono (fun x y H =>
        ⟨H.1,mem_union_left _ H.2.1,H.2.2⟩)))
      have v := ih (R:=R) (k+1) (a+2^d) (fun g => h (g.mono (fun x y H =>
        ⟨H.1,mem_union_right _ H.2.1,H.2.2⟩)))
      have sep : (∀ y ∈ L, y < a+2^d) ∧ ∀ y ∈ D, a+2^d ≤ y :=
        ⟨fun _ H => (mem_Ico.mp H).2,fun _ H => (mem_Ico.mp H).1⟩
      have ll := ih (R:=S D) k a (fun g => h ((extend (by omega) g _ (p D) (.inl sep)).mono
        (fun _ _ H => ⟨(mem_filter.mp H.1).1,H.2⟩)))
      have vv := ih (R:=S L) k (a+2^d) (fun g => h ((extend (by omega) g _ (p L) (.inr sep)).mono
        (fun _ _ H => ⟨(mem_filter.mp H.1).1,union_comm D L ▸ H.2⟩)))
      calc
        _ ≤ (∑ i ∈ R, cost E (k+1) L i) + (∑ i ∈ R, cost E (k+1) D i) +
            2 * (∑ i ∈ S D, cost E k L i) + 2 * (∑ i ∈ S L, cost E k D i) := by
          unfold S
          simp only [mul_sum,sum_filter,← sum_add_distrib, mul_ite, mul_zero]
          apply sum_le_sum
          intro i _
          unfold cost
          rw [pow_succ' 4 k,show line E i (L ∪ D) = line E i L ∪ line E i D from filter_union ..]
          exact point _ _ _ _ (card_union_le ..)
        _ ≤ _ := by
          refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l v)
            (Nat.mul_le_mul_left 2 ll)) (Nat.mul_le_mul_left 2 vv)).trans ?_
          rw [pow_succ,pow_succ]; exact le_of_eq (by ring)
end TGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical
namespace TGrid
variable {E : RelN} {r k B : ℕ}
def tile (B i : ℕ) := Ico (i*B) (i*B+B)
def flipR (E : RelN) : RelN := fun i j => E j i
def strip (E : RelN) (B : ℕ) : RelN := fun i y => ∃ x ∈ tile B i, E x y
def box (E : RelN) (B : ℕ) : RelN := fun i j => ∃ y ∈ tile B j, strip E B i y
def mass (E : RelN) (S T : Finset ℕ) : ℕ := ∑ x ∈ S, ∑ y ∈ T, if E x y then 1 else 0
def total (E : RelN) (n : ℕ) := mass E (range n) (range n)

lemma tile_div (hB : 0 < B) {i x : ℕ} (hx : x ∈ tile B i) : x / B = i := by
  obtain ⟨l,u⟩ := mem_Ico.mp hx
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB).mpr
    (by rwa [Nat.succ_mul]))) ((Nat.le_div_iff_mul_le hB).mpr l)

lemma strip_free (hB : 0 < B) (h : ¬ Grid r r E) : ¬ Grid r r (strip E B) := by
  intro hg
  apply h
  apply hg.lift (f:=(· / B)) (g:=id) (fun _ _ le => Nat.div_le_div_right le) monotone_id
  rintro i y ⟨x,hx,he⟩
  exact ⟨x,y,he,tile_div hB hx,rfl⟩

lemma box_free (hB : 0 < B) (h : ¬ Grid r r E) : ¬ Grid r r (box E B) :=
  fun g => strip_free (E:=flipR (strip E B)) hB (fun l => strip_free hB h l.flip) g.flip

lemma splitSum (B q : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (q*B), f x = ∑ i ∈ range q, ∑ x ∈ tile B i, f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,← sum_range_add_sum_Ico _ (Nat.le_add_right (q*B) B),ih,sum_range_succ]
    rfl

lemma blocks (q B : ℕ) (E : RelN) :
    total E (q*B) = ∑ i ∈ range q, ∑ j ∈ range q, mass E (tile B i) (tile B j) := by
  unfold total mass
  rw [splitSum]
  apply sum_congr rfl
  intro i _
  simp_rw [splitSum B q]
  rw [sum_comm]

lemma mass_le (E : RelN) (S T : Finset ℕ) :
    mass E S T ≤ #{x ∈ S | ∃ y ∈ T, E x y} * #{y ∈ T | ∃ x ∈ S, E x y} := by
  unfold mass
  simp only [sum_boole,Nat.cast_id]
  let U := S.filter (fun x => ∃ y ∈ T, E x y)
  rw [← show ∑ x ∈ U, #(T.filter (E x)) = ∑ x ∈ S, #(T.filter (E x)) from by
    apply sum_subset (filter_subset ..)
    intro x hx h
    by_contra! p
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero p)
    exact h (mem_filter.mpr ⟨hx,y,mem_filter.mp hy⟩)]
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,x,(mem_filter.mp hx).1,(mem_filter.mp hy).2⟩

def vcost (E : RelN) (k B i j : ℕ) := cost (strip E B) k (tile B j) i

lemma block_bound (E : RelN) (k B i j : ℕ) :
    2 * mass E (tile B i) (tile B j) ≤
    2 * 4^k * (if box E B i j then 1 else 0) + vcost E k B i j + vcost (flipR E) k B j i := by
  by_cases h : box E B i j
  · rw [if_pos h, mul_one]
    let X := #(line (strip (flipR E) B) j (tile B i))
    let Y := #(line (strip E B) i (tile B j))
    have hl : mass E (tile B i) (tile B j) ≤ X*Y := by
      refine (mass_le E (tile B i) (tile B j)).trans (Nat.mul_le_mul ?_ ?_) <;>
        (apply card_le_card; intro x p; obtain ⟨u,v⟩ := mem_filter.mp p; exact mem_filter.mpr ⟨u,v⟩) 
    have ha : 2 * mass E (tile B i) (tile B j) ≤ X^2 + Y^2 :=
      (Nat.mul_le_mul_left 2 hl).trans (by rw [← mul_assoc]; exact two_mul_le_add_sq ..)
    change _ ≤ 2 * 4^k + (Y^2 - 4^k) + (X^2 - 4^k)
    omega
  · have hz : mass E (tile B i) (tile B j) = 0 := by
      apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      exact fun y hy => if_neg (fun p => h ⟨y, hy, x, hx, p⟩)
    rw [hz]; omega

lemma vcost_bound (d q : ℕ) (h : ¬ Grid (k+1) (k+1) E) :
    ∑ i ∈ range q, ∑ j ∈ range q, vcost E k (2^d) i j ≤
    q * ((k+1) * 2^k * (2^d)^2) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (by rw [card_range, smul_eq_mul]))
  intro j _
  exact energy (k+1) d k (j*2^d) (fun g => strip_free (B:=2^d) (by positivity) h
    (g.mono (fun _ _ H => H.2.2)))

lemma step (d q : ℕ) (h : ¬ Grid (k+1) (k+1) E) :
    total E (q*2^d) ≤ 4^k * total (box E (2^d)) q + q * ((k+1) * 2^k * (2^d)^2) := by
  rw [blocks]
  have h1 := vcost_bound d q h
  have h2 := vcost_bound (E:=flipR E) d q (k:=k) (fun hg => h hg.flip)
  rw [sum_comm] at h2
  have hp := sum_le_sum (s:= range q) (fun i _ => sum_le_sum (s:=range q)
    (fun j _ => block_bound E k (2^d) i j))
  simp only [sum_add_distrib,← mul_sum] at hp
  unfold total mass
  unfold mass at hp
  rw [mul_assoc] at hp
  omega


lemma fringe (E : RelN) (n b : ℕ) (hb : b ≤ n) :
    total E n ≤ total E b + 2 * (n-b)*n := by
  unfold total mass
  rw [← sum_range_add_sum_Ico _ hb]
  have hu (x : ℕ) (T : Finset ℕ) : (∑ y ∈ T, if E x y then 1 else 0) ≤ #T := by
    rw [sum_boole,Nat.cast_id]
    exact card_filter_le ..
  have hl : (∑ x ∈ Ico b n, ∑ y ∈ range n, if E x y then 1 else 0) ≤ (n-b)*n :=
    (sum_le_sum (fun x _ => hu x (range n))).trans (by simp)
  have hh : (∑ x ∈ range b, ∑ y ∈ range n, if E x y then 1 else 0) ≤
      (∑ x ∈ range b, ∑ y ∈ range b, if E x y then 1 else 0) + n*(n-b) := by
    simp_rw [← sum_range_add_sum_Ico (fun y => if E _ y then 1 else 0) hb, sum_add_distrib]
    exact Nat.add_le_add_left ((sum_le_sum (fun x _ => hu x (Ico b n))).trans
      (by simp; gcongr)) _
  nlinarith

def density (k : ℕ) := 2 * (2^(2*k+1)) * ((k+1) * 2^k + 2)

lemma sparse (k n : ℕ) (h : ¬ Grid (k+1) (k+1) E) :
    total E n ≤ density k * n := by
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,total,mass]
    let d := 2*k+1
    let B : ℕ := 2^d
    have e : B = 2*4^k := by unfold B d; rw [pow_succ',pow_mul]; rfl
    have hB : 1 < B := by rw [e]; have : 0 < (4:ℕ)^k := by positivity
                          omega
    let q := n / B
    have l : q*B ≤ n := Nat.div_mul_le_self .. 
    have rem : n-q*B ≤ B := by
      have hrem : n < (q+1)*B := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self q)
      rw [add_mul,one_mul] at hrem; omega
    have hq := ih q (Nat.div_lt_self (by omega) hB) (box_free (by omega : 0 < B) h)
    have ht := step d q h
    calc
      _ ≤ total E (q*B) + 2*(n-q*B)*n := fringe E n (q*B) l
      _ ≤ (4^k * (density k * q) + q*((k+1)*2^k*B^2)) + 2*B*n :=
        Nat.add_le_add (ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)) (by gcongr)
      _ = (B*((k+1)*2^k+2) + B*((k+1)*2^k))*(q*B) + 2*B*n := by
        change (4^k * (2 * B * _ * q) + _) + _ = _
        rw [e]; ring
      _ ≤ (B*((k+1)*2^k+2) + B*((k+1)*2^k))*n + 2*B*n := by gcongr
      _ = density k*n := by unfold density; unfold B d; ring

open TwinWidthI.GridThm
lemma density_lt (k : ℕ) : 12 * (density k : ℝ) < cMT (k+1) := by
  unfold density cMT
  push_cast
  rw [pow_succ' (2:ℝ) (2*k),show 4*(k+1) = 2*k+k+k+4 by omega,
    pow_add _ _ 4,pow_add _ _ k,pow_add _ _ k]
  let x := (2:ℝ)^k
  let y := (2:ℝ)^(2*k)
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hy : 0 < y := by unfold y; positivity
  have a : 48 * (((k:ℝ)+1)*x+2) ≤ 48*((k:ℝ)+3)*x := by linarith
  have b : 48*((k:ℝ)+3) < 8/3 * (k+1+1:ℝ)^2 * 16 := by nlinarith
  have e := mul_lt_mul_of_pos_right (a.trans_lt (mul_lt_mul_of_pos_right b (by linarith : 0 < x)))
    (show 0 < y*x by positivity)
  have f := mul_le_mul_of_nonneg_left hx (show 0 ≤ 48 * (((k:ℝ)+1)*x+2)*y by positivity)
  unfold x y at *
  linarith
end TGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm
namespace TGrid
variable {n m t : ℕ} {E : RelN}

lemma cover (ht : 0 < t) (P : ℕ → Fin n → Prop) (hp : ∀ i < t, ∃ x, P i x)
    (hs : ∀ i < t, ∀ j < t, i < j → ∀ x y, P i x → P j y → x < y) :
    ∃ r, IsCutSeq t n r ∧ ∀ i : Fin t, ∀ x, P i x → x ∈ cutPart r i := by
  let S (i : ℕ) := univ.filter (P i)
  have ne (i : ℕ) (hi : i < t) : (S i).Nonempty := by
    obtain ⟨x,hx⟩ := hp i hi
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  let r (i : Fin (t+1)) := if h : i.val < t then
    (if i.val = 0 then 0 else ((S i).min' (ne i h)).val) else n
  have hr (i : Fin t) (x : Fin n) (hx : P i x) : r i.castSucc ≤ x.val ∧ x.val < r i.succ := by
    simp only [r,Fin.val_castSucc,Fin.val_succ,dif_pos i.isLt]
    constructor
    · split
      · omega
      exact (S i).min'_le _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    split
    · rename_i a
      rw [if_neg (by omega)]
      exact hs i i.isLt _ a (by omega) x _ hx
        (mem_filter.mp ((S _).min'_mem (ne _ a))).2
    exact x.isLt
  refine ⟨r,⟨Fin.strictMono_iff_lt_succ.mpr ?_,by simp [r,ht],by simp [r]⟩,
    fun i x hx => mem_filter.mpr ⟨mem_univ _,hr i x hx⟩⟩
  intro i
  obtain ⟨x,hx⟩ := hp i i.isLt
  exact lt_of_le_of_lt (hr i x hx).1 (hr i x hx).2

lemma envelope (ht : 0 < t) (x : ℕ → ℕ → ℕ) (R : ℕ → Finset (Fin n))
    (hn : ∀ i < t, ∀ j < t, (R (x i j)).Nonempty)
    (hs : ∀ i < t, ∀ j < t, ∀ u < t, ∀ v < t, i < u →
      ∀ a ∈ R (x i j), ∀ b ∈ R (x u v), a < b) :
    ∃ r, IsCutSeq t n r ∧ ∀ i j : Fin t, R (x i j) ⊆ cutPart r i := by
  obtain ⟨r,h,hp⟩ := cover ht (fun i a => ∃ j < t, a ∈ R (x i j)) (by
    intro i hi
    obtain ⟨a,ha⟩ := hn i hi 0 ht
    exact ⟨a,0,ht,ha⟩) (by
    rintro i hi u hu iu a b ⟨j,hj,ha⟩ ⟨v,hv,hb⟩
    exact hs i hi j hj u hu v hv iu a ha b hb)
  exact ⟨r,h,fun i j _ ha => hp i _ ⟨j,j.isLt,ha⟩⟩

lemma single_cover (ht : 0 < t) (x : ℕ → ℕ → ℕ) (hn : ∀ i < t, ∀ j < t, x i j < n)
    (hs : ∀ i < t, ∀ j < t, ∀ u < t, ∀ v < t, i < u → x i j < x u v) :
    ∃ r, IsCutSeq t n r ∧ ∀ i j : Fin t, (⟨x i j,hn i i.isLt j j.isLt⟩ : Fin n) ∈ cutPart r i := by
  obtain ⟨r,h,hp⟩ := cover ht (fun i (a : Fin n) => ∃ j < t, a.val = x i j)
    (fun i hi => ⟨⟨_,hn i hi 0 ht⟩,0,ht,rfl⟩) (by
      rintro i hi u hu iu a b ⟨j,hj,ha⟩ ⟨v,hv,hb⟩
      exact Fin.lt_def.mpr (by rw [ha,hb]; exact hs i hi j hj u hu v hv iu))
  exact ⟨r,h,fun i j => hp i _ ⟨j,j.isLt,rfl⟩⟩

lemma card_mass {α : Type*} (s : Finset α) (f : α → ℕ × ℕ)
    (h : ∀ p ∈ s, (f p).1 < n ∧ (f p).2 < n ∧ E (f p).1 (f p).2)
    (hinj : Set.InjOn f s) : s.card ≤ total E n := by
  unfold total mass
  rw [← sum_product' _ _ (fun x y => if E x y then 1 else 0),
    ← card_filter (fun p : ℕ × ℕ => E p.1 p.2)]
  refine card_le_card_of_injOn f ?_ hinj
  intro x hx
  obtain ⟨a,b,c⟩ := h x hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr a,mem_range.mpr b⟩,c⟩

lemma mt (t n m : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ n) (_hm : 1 ≤ m)
    (M : Matrix (Fin n) (Fin m) Bool)
    (hones : cMT t * (max n m : ℕ) ≤
      ((Finset.univ.filter (fun p : Fin n × Fin m => M p.1 p.2 = true)).card : ℝ)) :
    HasGridMinor M t := by
  let E : RelN := fun i j => ∃ (u : i < n) (v : j < m), M ⟨i,u⟩ ⟨j,v⟩ = true
  have g : Grid t t E := by
    by_contra h
    cases t with
    | zero => omega
    | succ k =>
      have l := card_mass (E:=E) (n:=max n m)
        (univ.filter (fun p : Fin n × Fin m => M p.1 p.2 = true))
        (fun p => (p.1.val,p.2.val)) (by
          intro p h
          exact ⟨lt_of_lt_of_le p.1.isLt (le_max_left ..),lt_of_lt_of_le p.2.isLt (le_max_right ..),
            p.1.isLt,p.2.isLt,(mem_filter.mp h).2⟩)
        (by intro x _ y _ e; exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
      have lr : ((univ.filter (fun p : Fin n × Fin m => M p.1 p.2 = true)).card : ℝ) ≤
          density k * (max n m : ℕ) := by exact_mod_cast l.trans (sparse k _ h)
      have p : 0 < (max n m : ℕ) := by omega
      have q : (density k:ℝ) < cMT (k+1) := by linarith [density_lt k, Nat.cast_nonneg (α:=ℝ) (density k)]
      exact (not_le_of_gt (mul_lt_mul_of_pos_right q (by exact_mod_cast p : (0:ℝ) < (max n m : ℕ)))) (hones.trans lr)
  obtain ⟨x,y,hx,hr,hc⟩ := g
  have a (i : ℕ) (hi : i < t) (j : ℕ) (hj : j < t) : x i j < n := (hx i hi j hj).choose
  have b (i : ℕ) (hi : i < t) (j : ℕ) (hj : j < t) : y i j < m := (hx i hi j hj).choose_spec.choose
  obtain ⟨r,ra,rb⟩ := single_cover ht x a hr
  obtain ⟨c,ca,cb⟩ := single_cover ht (fun j i => y i j) (fun j hj i hi => b i hi j hj)
    (fun j hj i hi v hv u hu => hc i hi j hj u hu v hv)
  exact ⟨r,c,ra,ca,fun i j => ⟨_,rb i j,_,cb j i,(hx i i.isLt j j.isLt).choose_spec.choose_spec⟩⟩

end TGrid
theorem solution (t n m : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (M : Matrix (Fin n) (Fin m) Bool)
    (hones : cMT t * (max n m : ℕ) ≤
      ((Finset.univ.filter (fun p : Fin n × Fin m => M p.1 p.2 = true)).card : ℝ)) :
    HasGridMinor M t := TGrid.mt t n m ht hn hm M hones
