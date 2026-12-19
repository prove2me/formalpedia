-- Prove2me | solution 1 for MounirSy.DigitCutInformation
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-19T15:58:40.856396+00:00
-- url     : https://prove2.me/submissions/fb36f288-f026-4693-805a-eb6578f0cd37

/-
Digit cuts in dense sets with bounded representation functions
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

A structural result for Green's Problem 34. Read unordered, hi, lo,
Spaced and info, then green_structure and two_cuts. Theorems volume_bound
and overlap_bound allow a separate subset and shift at each modulus.
The number of independent cuts is sharp by arbitrarily_large_products.
The final theorem basis_restriction is conditional.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 800000

/-! # I. Ordered and unordered representations -/


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

/-- The two entries of an ordered representation are both drawn from A. -/
def pairs (A : Finset ℕ) (n : ℕ) :=
  (A ×ˢ A).filter fun z => z.1 + z.2 = n

def unordered (A : Finset ℕ) (n : ℕ) :=
  (pairs A n).filter fun z => z.1 ≤ z.2

def Bounded (A : Finset ℕ) (s : ℕ) : Prop :=
  ∀ n, (pairs A n).card < 2^(s+1)

lemma mem_pairs {x y : ℕ} :
    (x,y) ∈ pairs A n ↔ x ∈ A ∧ y ∈ A ∧ x+y=n := by
  simp only [pairs,mem_filter,mem_product,and_assoc]

lemma of_unordered (h : ∀ n, (unordered A n).card < 2^s) : Bounded A s := by
  intro n
  have hs : pairs A n ⊆ unordered A n ∪ (unordered A n).image Prod.swap := by
    rintro ⟨x,y⟩ hx
    rcases le_total x y with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
    obtain ⟨h1,h2,h3⟩ := mem_pairs.mp hx
    exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
      ⟨mem_pairs.mpr ⟨h2,h1,by omega⟩,he⟩,rfl⟩)
  have hv := (card_le_card hs).trans (card_union_le _ _)
  have hi : ((unordered A n).image Prod.swap).card ≤ (unordered A n).card := card_image_le
  have := h n
  rw [pow_succ]
  omega

lemma Bounded.subset (h : Bounded A s) (hs : B ⊆ A) : Bounded B s := by
  intro n
  refine lt_of_le_of_lt (card_le_card ?_) (h n)
  rintro ⟨x,y⟩ hv
  exact mem_pairs.mpr (by
    obtain ⟨h1,h2,h3⟩ := mem_pairs.mp hv
    exact ⟨hs h1,hs h2,h3⟩)

lemma Bounded.base (h : Bounded A 0) : A.card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  have hxy : (pairs A (x+y)).card ≤ 1 := by have := h (x+y); norm_num at this; omega
  have he : (x,y) = (y,x) := card_le_one_iff.mp hxy
    (mem_pairs.mpr ⟨hx,hy,rfl⟩) (mem_pairs.mpr ⟨hy,hx,add_comm _ _⟩)
  exact congrArg Prod.fst he

/-- Each summand can be moved into a disjoint copy, giving twice as many pairs. -/
lemma Bounded.copies (h : Bounded A (s+1)) (hs : B ⊆ A)
    (f : ℕ → ℕ) (hf : ∀ a ∈ B, f a ∈ A ∧ f a ∉ B)
    (p q : ℕ) (he : ∀ a ∈ B, f a + p = a + q) : Bounded B s := by
  intro n
  let U := pairs B n
  let L (z : ℕ × ℕ) := (f z.1, z.2)
  let R (z : ℕ × ℕ) := (z.1, f z.2)
  have hL : (U.image L).card = U.card := by
    apply card_image_of_injOn
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hx
    obtain ⟨_,_,h1⟩ := mem_pairs.mp hab
    obtain ⟨_,_,h2⟩ := mem_pairs.mp hcd
    have hh : b = d := congrArg Prod.snd hx
    exact Prod.ext (show a=c by omega) hh
  have hR : (U.image R).card = U.card := by
    apply card_image_of_injOn
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hx
    obtain ⟨_,_,h1⟩ := mem_pairs.mp hab
    obtain ⟨_,_,h2⟩ := mem_pairs.mp hcd
    have hh : a = c := congrArg Prod.fst hx
    exact Prod.ext hh (show b=d by omega)
  have hd : Disjoint (U.image L) (U.image R) := by
    apply disjoint_left.mpr
    intro x hl hr
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hl
    obtain ⟨⟨c,d⟩,hc,e⟩ := mem_image.mp hr
    have e' : c = f a := congrArg Prod.fst e
    exact (hf a (mem_pairs.mp ha).1).2 (e' ▸ (mem_pairs.mp hc).1)
  have hsub : U.image L ∪ U.image R ⊆ pairs A (n+q-p) := by
    intro z hz
    rcases mem_union.mp hz with hl | hr
    · obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hl
      obtain ⟨hh,hb,hab⟩ := mem_pairs.mp ha
      exact mem_pairs.mpr ⟨(hf a hh).1,hs hb,by have := he a hh; dsimp; omega⟩
    · obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hr
      obtain ⟨hh,hb,hab⟩ := mem_pairs.mp ha
      exact mem_pairs.mpr ⟨hs hh,(hf b hb).1,by have := he b hb; dsimp; omega⟩
  have hh := lt_of_le_of_lt (card_le_card hsub) (h (n+q-p))
  rw [card_union_of_disjoint hd,hL,hR,pow_succ] at hh
  change U.card < 2^(s+1)
  omega

end DigitCuts
end

/-! # II. Rows and common offsets -/

noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

def hi (m t a : ℕ) := (a+t)/m
def lo (m t a : ℕ) := (a+t)%m

lemma read_off (m t a : ℕ) : m * hi m t a + lo m t a = a+t :=
  Nat.div_add_mod _ _

lemma recover (hr : hi m t a = hi m t b) (hc : lo m t a = lo m t b) : a = b := by
  have h := read_off m t a
  rw [hr,hc,read_off] at h
  omega

def fibre (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) := A.filter fun a => f a = y

lemma fibre_spec {f : ℕ → ℕ} : a ∈ fibre A f u ↔ a ∈ A ∧ f a = u :=
  mem_filter

lemma fibre_sub (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : fibre A f y ⊆ A :=
  filter_subset _ _

def rows (A : Finset ℕ) (m t x : ℕ) := (fibre A (lo m t) x).image (hi m t)

lemma rows_spec {x : ℕ} :
    u ∈ rows A m t x ↔ ∃ a ∈ A, lo m t a = x ∧ hi m t a = u := by
  simp only [rows,mem_image,fibre_spec,and_assoc]

lemma self_row (m t : ℕ) (ha : a ∈ A) : hi m t a ∈ rows A m t (lo m t a) :=
  rows_spec.mpr ⟨a,ha,rfl,rfl⟩

lemma rows_sub (A : Finset ℕ) (m t x : ℕ) : rows A m t x ⊆ A.image (hi m t) :=
  image_mono _ (fibre_sub _ _ _)

/-- Points in row u whose offset occurs in a different row v. -/
def shared (A : Finset ℕ) (m t u v : ℕ) :=
  (fibre A (hi m t) u).filter fun a => v ∈ (rows A m t (lo m t a)).erase u

lemma shared_spec : a ∈ shared A m t u v ↔
    (a ∈ A ∧ hi m t a = u) ∧ v ≠ u ∧ v ∈ rows A m t (lo m t a) := by
  simp only [shared,mem_filter,fibre_spec,mem_erase]

lemma shared_sub (A : Finset ℕ) (m t u v : ℕ) :
    shared A m t u v ⊆ fibre A (hi m t) u := filter_subset _ _

lemma shared_A (A : Finset ℕ) (m t u v : ℕ) :
    shared A m t u v ⊆ A := (shared_sub ..).trans (fibre_sub ..)

lemma Bounded.shared (h : Bounded A (s+1)) (m t u v : ℕ) :
    Bounded (DigitCuts.shared A m t u v) s := by
  have hmate : ∀ a ∈ DigitCuts.shared A m t u v, ∃ b, b ∈ A ∧
      b ∉ DigitCuts.shared A m t u v ∧ b + m*u = a + m*v := by
    intro a ha
    obtain ⟨⟨_,hra⟩,hne,hr⟩ := shared_spec.mp ha
    obtain ⟨b,hb,hcb,hrb⟩ := rows_spec.mp hr
    refine ⟨b,hb,fun hh => hne (hrb.symm.trans (shared_spec.mp hh).1.2),?_⟩
    have h1 := read_off m t a
    have h2 := read_off m t b
    rw [hra] at h1
    rw [hrb,hcb] at h2
    omega
  choose! f hf using hmate
  exact h.copies (shared_A ..) f (fun x hx => ⟨(hf x hx).1,(hf x hx).2.1⟩)
    (m*u) (m*v) (fun x hx => (hf x hx).2.2)

lemma near_in_row (hm : 0 < m) (he : hi m t a = hi m t b) : a < b+m := by
  have h1 := read_off m t a
  have h2 := read_off m t b
  have h3 : lo m t a < m := Nat.mod_lt _ hm
  rw [he] at h1
  omega

lemma near_rows (hm : 0 < m) (hab : a < b+m) : hi m t a ≤ hi m t b + 1 := by
  have h := Nat.div_le_div_right (c := m)
    (show a+t ≤ b+t+m by omega)
  rw [Nat.add_div_right _ hm] at h
  exact h

/-- A short interval meets at most two of the longer rows. No relation
between the offsets is needed. -/
lemma two_rows {k z : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ((fibre A (hi k u) z).image (hi m t)).card ≤ 2 := by
  let S := (fibre A (hi k u) z).image (hi m t)
  suffices ∀ a ∈ S, ∀ b ∈ S, a ≤ b+1 by
    by_cases h : S.Nonempty
    · have hs : S ⊆ {S.min' h,S.min' h+1} := by
        intro a ha
        have := this a ha _ (min'_mem S h)
        have := min'_le S a ha
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
    · change S.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp h]
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hh := near_in_row hk ((fibre_spec.mp hx).2.trans (fibre_spec.mp hy).2.symm)
  exact near_rows (lt_of_lt_of_le hk hkm) (by omega : x < y+m)

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

lemma sum_fibres {M : Type} [AddCommMonoid M] (A : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → M) :
    ∑ y ∈ A.image f, ∑ a ∈ fibre A f y, w a = ∑ a ∈ A, w a :=
  sum_fiberwise_of_maps_to (fun _ ha => mem_image_of_mem _ ha) w

lemma neighbour_sum (A : Finset ℕ) (f g : ℕ → ℕ) (w : ℕ → ℕ → ℝ) :
    ∑ y ∈ A.image f, ∑ z ∈ (fibre A f y).image g, w y z =
    ∑ z ∈ A.image g, ∑ y ∈ (fibre A g z).image f, w y z := by
  have he (f g : ℕ → ℕ) (x : ℕ) (h : ℕ → ℝ) :
      ∑ z ∈ (fibre A f x).image g, h z =
      ∑ z ∈ A.image g, if ∃ a ∈ A, f a = x ∧ g a = z then h z else 0 := by
    rw [← sum_filter]
    congr 1
    ext z
    simp only [mem_image,mem_filter,fibre_spec,and_assoc]
    exact ⟨fun ⟨a,ha,hx,hg⟩ => ⟨⟨a,ha,hg⟩,⟨a,ha,hx,hg⟩⟩,And.right⟩
  simp_rw [he f g]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [he g f]
  refine sum_congr rfl fun y _ => ?_
  have eq : (∃ a ∈ A, f a = y ∧ g a = z) ↔ (∃ a ∈ A, g a = z ∧ f a = y) :=
    by constructor <;> rintro ⟨a,ha,h1,h2⟩ <;> exact ⟨a,ha,h2,h1⟩
  simp only [eq]

lemma short_overlap (A : Finset ℕ) (t u : ℕ) (hk : 0 < k) (hkm : k ≤ m)
    (w : ℕ → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∑ y ∈ A.image (hi m t), ∑ z ∈ (fibre A (hi m t) y).image (hi k u), w z ≤
      2 * ∑ z ∈ A.image (hi k u), w z := by
  rw [neighbour_sum A (hi m t) (hi k u) (fun _ z => w z), mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw z)
  exact_mod_cast two_rows (A := A) (t := t) (u := u) (z := z) hk hkm

lemma row_sum (A : Finset ℕ) (m t x : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ rows A m t x, f y =
    ∑ a ∈ fibre A (lo m t) x, f (hi m t a) := by
  apply sum_image
  intro a ha b hb he
  exact recover he ((fibre_spec.mp ha).2.trans (fibre_spec.mp hb).2.symm)

lemma shared_sum (A : Finset ℕ) (m t : ℕ) (f w : ℕ → ℝ) :
    ∑ a ∈ A, w a * (∑ v ∈ (rows A m t (lo m t a)).erase (hi m t a), f v) =
    ∑ u ∈ A.image (hi m t), ∑ v ∈ A.image (hi m t),
      f v * ∑ a ∈ shared A m t u v, w a := by
  let R := hi m t
  rw [← sum_fibres A R]
  refine sum_congr rfl fun u _ => ?_
  simp only [shared, sum_filter, mul_ite, mul_zero, mul_sum]
  rw [sum_comm (s := A.image (hi m t))]
  refine sum_congr rfl fun a ha => ?_
  rw [show hi m t a = u from (fibre_spec.mp ha).2, ← sum_filter]
  have hs := (erase_subset u (rows A m t (lo m t a))).trans (rows_sub ..)
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  exact sum_congr rfl fun v _ => mul_comm _ _

end DigitCuts
end

/-! # III. Weighted counts and induction over cuts -/

noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

def UnitWeight (f : ℕ → ℝ) : Prop := ∀ y, 0 ≤ f y ∧ f y ≤ 1

lemma weighted_cs (A : Finset ℕ) (g T : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ x ∈ A, g x * T x)^2 ≤ (∑ x ∈ A, g x) * ∑ x ∈ A, g x * T x^2 := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun x => √(g x)) (fun x => √(g x) * T x)
  simpa only [← mul_assoc, Real.mul_self_sqrt (hg _),mul_pow,Real.sq_sqrt (hg _)] using h

lemma column_cs (A : Finset ℕ) (m t : ℕ) (w g f : ℕ → ℝ)
    (hw : UnitWeight w) (hg : UnitWeight g) (hf : UnitWeight f)
    (he : ∀ a, w a ≤ f (hi m t a) * g (lo m t a))
    (hg' : ∑ x ∈ A.image (lo m t), g x ≤ √(m:ℝ)) :
    (∑ a ∈ A, w a)^2 ≤ √(m:ℝ) * ∑ a ∈ A, w a *
      (∑ v ∈ rows A m t (lo m t a), f v) := by
  let C := lo m t
  let D := A.image C
  let V := fun x => ∑ a ∈ fibre A C x, w a
  let F := fun x => ∑ v ∈ rows A m t x, f v
  have hv (x : ℕ) : 0 ≤ V x := sum_nonneg fun a _ => (hw a).1
  have hk (x : ℕ) : V x ≤ g x * F x := by
    unfold V F
    rw [row_sum,mul_sum]
    refine sum_le_sum fun a ha => ?_
    have h := he a
    rw [show lo m t a = x from (fibre_spec.mp ha).2,mul_comm] at h
    exact h
  let T := fun x => V x / g x
  have eq (x : ℕ) : g x * T x = V x := by
    dsimp [T]
    by_cases hz : g x = 0
    · have h := hk x
      rw [hz,zero_mul] at h
      rw [hz,zero_mul]
      exact le_antisymm (hv x) h
    · exact mul_div_cancel₀ _ hz
  have ht (x : ℕ) : g x * (T x)^2 ≤ V x * F x := by
    rw [sq,← mul_assoc,eq]
    apply mul_le_mul_of_nonneg_left _ (hv x)
    by_cases hz : g x = 0
    · simp only [T,hz,div_zero]
      exact sum_nonneg fun y _ => (hf y).1
    · apply (div_le_iff₀ (lt_of_le_of_ne (hg x).1 (Ne.symm hz))).mpr
      rw [mul_comm]
      exact hk x
  have h := weighted_cs D g T (fun x => (hg x).1)
  simp_rw [eq] at h
  have h1 : ∑ x ∈ D, V x = ∑ a ∈ A, w a := sum_fibres A C w
  have h2 : ∑ x ∈ D, V x * F x = ∑ a ∈ A, w a * F (C a) := by
    rw [← sum_fibres A C]
    refine sum_congr rfl fun x _ => ?_
    unfold V
    rw [sum_mul]
    exact sum_congr rfl fun a ha => by rw [(fibre_spec.mp ha).2]
  rw [h1] at h
  apply h.trans
  refine mul_le_mul hg' ?_ (sum_nonneg fun x _ => mul_nonneg (hg x).1 (sq_nonneg _))
    (Real.sqrt_nonneg _)
  exact (sum_le_sum fun x _ => ht x).trans_eq h2

lemma one_cut (A : Finset ℕ) (m t : ℕ) (w z g f : ℕ → ℝ)
    (hw : UnitWeight w) (hz : UnitWeight z) (hg : UnitWeight g) (hf : UnitWeight f)
    (he : ∀ a, w a = z a * (f (hi m t a) * g (lo m t a)))
    (hg' : ∑ x ∈ A.image (lo m t), g x ≤ √(m:ℝ)) :
    (∑ a ∈ A, w a)^2 ≤ √(m:ℝ) * ((∑ a ∈ A, w a) +
      ∑ u ∈ A.image (hi m t), ∑ v ∈ A.image (hi m t),
        f v * (f u * ∑ a ∈ shared A m t u v, z a)) := by
  have hle (a : ℕ) : w a ≤ f (hi m t a) * g (lo m t a) := by
    rw [he]
    exact mul_le_of_le_one_left (mul_nonneg (hf _).1 (hg _).1) (hz _).2
  apply (column_cs A m t w g f hw hg hf hle hg').trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine le_trans (b := (∑ a ∈ A, w a) + ∑ a ∈ A, w a *
      ∑ v ∈ (rows A m t (lo m t a)).erase (hi m t a), f v) ?_ ?_
  · rw [← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    rw [← add_sum_erase _ f (self_row m t ha),mul_add]
    exact add_le_add_left (mul_le_of_le_one_right (hw a).1 (hf _).2) _
  rw [shared_sum]
  apply add_le_add_right
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hf v).1
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [he,(shared_spec.mp ha).1.2,mul_comm (f u) (z a)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hf u).1 (hg _).2) (hz a).1

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {M T : ℕ → ℕ} {f g : ℕ → ℕ → ℝ} {q : ℝ}

/-- The s cuts are made at M 1 through M s. M 0 is set to one. -/
def Spaced (M : ℕ → ℕ) (s : ℕ) (q : ℝ) : Prop :=
  M 0 = 1 ∧ ∀ i < s, 0 < M (i+1) ∧
    q^(2^(s-i) : ℕ) * √(M i : ℝ) ≤ √(M (i+1) : ℝ)

lemma Spaced.prev (h : Spaced M (s+1) q) : Spaced M s (q^2) := by
  refine ⟨h.1,fun i hi => ?_⟩
  rw [← pow_mul,← pow_succ']
  rw [show s-i+1 = s+1-i by omega]
  exact h.2 _ (by omega)

lemma Spaced.mono (h : Spaced M s q) (hq : 1 ≤ q) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s) :
    M i ≤ M j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hs := (h.2 j (by omega)).2
    have hb := (le_mul_of_one_le_left (Real.sqrt_nonneg (M j : ℝ))
      (one_le_pow₀ hq (n := 2^(s-j)))).trans hs
    have hh := (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg (M (j+1)))).mp hb
    exact (ih (by omega)).trans (by exact_mod_cast hh)

def Admissible (A : Finset ℕ) (M T : ℕ → ℕ) (f g : ℕ → ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ i < s, UnitWeight (f i) ∧ UnitWeight (g i) ∧
    ∑ x ∈ A.image (lo (M (i+1)) (T i)), g i x ≤ √(M (i+1) : ℝ)

lemma Admissible.restrict (h : Admissible A M T f g s) (hb : B ⊆ A) (hl : l ≤ s) :
    Admissible B M T f g l := by
  intro i hi
  obtain ⟨hf,hg,hx⟩ := h i (hi.trans_le hl)
  exact ⟨hf,hg,le_trans (sum_le_sum_of_subset_of_nonneg (image_mono _ hb)
    (fun x _ _ => (hg x).1)) hx⟩

def testWeight (M T : ℕ → ℕ) (f g : ℕ → ℕ → ℝ) (s a : ℕ) :=
  ∏ i ∈ range s, f i (hi (M (i+1)) (T i) a) * g i (lo (M (i+1)) (T i) a)

lemma Admissible.weight (h : Admissible A M T f g s) :
    UnitWeight (testWeight M T f g s) := by
  intro a
  have hw (i : ℕ) (hi : i ∈ range s) := h i (mem_range.mp hi)
  have h0 (i : ℕ) (hi : i ∈ range s) (x y : ℕ) :
      0 ≤ f i x * g i y := mul_nonneg ((hw i hi).1 x).1 ((hw i hi).2.1 y).1
  refine ⟨prod_nonneg fun i hi => h0 i hi _ _, ?_⟩
  exact prod_le_one (fun i hi => h0 i hi _ _) fun i hi =>
    (mul_le_of_le_one_right ((hw i hi).1 _).1 ((hw i hi).2.1 _).2).trans ((hw i hi).1 _).2

def rowMass (A : Finset ℕ) (M T : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ range s, √(M (i+1) : ℝ) * ∑ y ∈ A.image (hi (M (i+1)) (T i)), f i y

lemma Admissible.mass_nonneg (h : Admissible A M T f g s) (B : Finset ℕ) :
    0 ≤ rowMass B M T f s :=
  sum_nonneg fun i hi => mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun y _ =>
    ((h i (mem_range.mp hi)).1 y).1)

lemma Admissible.mass_le (h : Admissible A M T f g s) {D : Finset ℕ} (hb : B ⊆ D) :
    rowMass B M T f s ≤ rowMass D M T f s := by
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (image_mono _ hb)
    fun y _ _ => ((h i (mem_range.mp hi)).1 y).1

lemma overlap_mass (ha : Admissible A M T f g s) (h : Spaced M (s+1) q) (hq : 1 ≤ q) :
    ∑ y ∈ A.image (hi (M (s+1)) (T s)),
      rowMass (fibre A (hi (M (s+1)) (T s)) y) M T f s ≤ 2 * rowMass A M T f s := by
  unfold rowMass
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (short_overlap _ _ _ (h.2 i (by omega)).1
    (h.mono hq (i := i+1) (by omega) le_rfl) _ (fun y => ((ha _ hi').1 y).1)) (Real.sqrt_nonneg _)

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {M T : ℕ → ℕ} {f g : ℕ → ℕ → ℝ} {q : ℝ}

lemma lift_square {R : Finset ℕ} {F K : ℕ → ℝ} {E : ℕ → ℕ → ℝ}
    {p p' : ℝ} (hf : UnitWeight F) (he : ∀ u v, q^2 * E u v ≤ q^2 * p + K u)
    (hk : ∀ u, 0 ≤ K u) (hK : ∑ u ∈ R, K u ≤ 2 * p' ) :
    q^2 * (∑ u ∈ R, ∑ v ∈ R, F v * (F u * E u v)) ≤
      (∑ v ∈ R, F v) * (q^2 * p * (∑ u ∈ R, F u) + 2 * p') := by
  let X := ∑ u ∈ R, F u
  have hx : 0 ≤ X := sum_nonneg fun i _ => (hf i).1
  rw [mul_sum]
  calc
    _ ≤ ∑ u ∈ R, X * (F u * (q^2*p + K u)) := by
      refine sum_le_sum fun u _ => ?_
      unfold X
      rw [mul_sum,sum_mul]
      refine sum_le_sum fun v _ => ?_
      rw [mul_left_comm (q^2),mul_left_comm (q^2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he u v) (hf u).1) (hf v).1
    _ = X * (q^2*p*X + ∑ u ∈ R, F u * K u) := by
      rw [← mul_sum]
      simp_rw [mul_add, sum_add_distrib,← sum_mul]
      unfold X
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hx
      exact (sum_le_sum fun u _ => mul_le_of_le_one_left (hk u) (hf u).2).trans hK

lemma quadratic {W X Y B L D : ℝ} (hq : 1 ≤ q) (hL : 0 ≤ L)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : q^2 * B ≤ L) (hw : W^2 ≤ L * (W+D))
    (hd : q^2 * D ≤ X * (q^2*B*X + 2*Y)) :
    q*W ≤ q*L + (Y + L*X) := by
  have hp : 0 ≤ q := by linarith
  have hm := mul_le_mul_of_nonneg_left hw (sq_nonneg q)
  have hh := mul_le_mul_of_nonneg_left hd hL
  have hk := mul_le_mul_of_nonneg_right hs (mul_nonneg hL (sq_nonneg X))
  have main : (q*W)^2 ≤ q*L*(q*W) + (Y+L*X)^2 := by
    linarith only [hm,hh,hk,sq_nonneg Y]
  by_contra! hn
  have ha := mul_pos (sub_pos.mpr hn)
    (show 0 < q*W + (Y+L*X) by
      have hb : 0 ≤ q*L := by positivity
      have hc : 0 ≤ L*X := by positivity
      linarith only [hn,hb,hc,hY])
  have hb := mul_nonneg (mul_nonneg hp hL) (show 0 ≤ Y+L*X by positivity)
  nlinarith only [ha,hb,main]

/-- Simultaneous estimate for arbitrary product weights on the s digit cuts. -/
theorem product_estimate (h : Bounded A s) (hs : Spaced M s q) (hq : 1 ≤ q)
    (ha : Admissible A M T f g s) :
    q * (∑ a ∈ A, testWeight M T f g s a) ≤ q * √(M s : ℝ) + rowMass A M T f s := by
  induction s generalizing A q with
  | zero =>
    have h1 : (A.card:ℝ) ≤ 1 := by exact_mod_cast h.base
    simpa [testWeight,rowMass,hs.1] using mul_le_mul_of_nonneg_left h1
      (show 0 ≤ q by linarith)
  | succ s ih =>
    let m := M (s+1)
    let t := T s
    let z := testWeight M T f g s
    let K := fun u => rowMass (fibre A (hi m t) u) M T f s
    let E := fun u v => ∑ a ∈ shared A m t u v, z a
    have h0 := ha.restrict (Subset.refl A) (Nat.le_succ s)
    obtain ⟨hf,hg,hc⟩ := ha s (by omega)
    have he (u v : ℕ) : q^2 * E u v ≤ q^2 * √(M s : ℝ) + K u := by
      have hw := ih (h.shared m t u v) hs.prev (one_le_pow₀ hq)
        (h0.restrict (shared_A ..) le_rfl)
      exact hw.trans (add_le_add_right (h0.mass_le (shared_sub ..)) _)
    have hv := lift_square hf he (fun u => h0.mass_nonneg _) (overlap_mass h0 hs hq)
    have hw := one_cut A m t _ z _ _ ha.weight h0.weight hg hf
      (fun a => prod_range_succ _ s) hc
    have hq' : q^2 * √(M s : ℝ) ≤ √(m:ℝ) := by
      refine le_trans ?_ (hs.2 s (by omega)).2
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [show s+1-s=1 by omega,pow_one]
    rw [rowMass,sum_range_succ]
    exact quadratic hq (Real.sqrt_nonneg _) (sum_nonneg fun i _ => (hf i).1)
      (h0.mass_nonneg A) hq' hw hv

end DigitCuts
end

/-! # IV. Local estimates and the information inequality -/

noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

def InRange (A : Finset ℕ) (N : ℕ) : Prop := ∀ a ∈ A, a < N

lemma bounded_codes {e : ℕ → ℕ} (h : Bounded A s) (hb : ∀ a ∈ A, e a < m)
    (he : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      e a + e b = e c + e d → a+b=c+d) :
    A.card^2 ≤ 2*m*2^(s+1) := by
  let p := A ×ˢ A
  let f := fun z : ℕ × ℕ => e z.1 + e z.2
  have hm : Set.MapsTo f (p : Set (ℕ × ℕ)) (range (2*m) : Set ℕ) := by
    rintro ⟨a,b⟩ ha
    obtain ⟨ha,hb'⟩ := mem_product.mp ha
    refine mem_range.mpr ?_
    change e a + e b < 2*m
    have h1 := hb a ha
    have h2 := hb b hb'
    omega
  have hs (n : ℕ) : (p.filter (fun z => f z = n)).card ≤ 2^(s+1) := by
    by_cases hn : (p.filter (fun z => f z = n)).Nonempty
    · obtain ⟨⟨a,b⟩,hab⟩ := hn
      obtain ⟨hab,h1⟩ := mem_filter.mp hab
      obtain ⟨ha,hb'⟩ := mem_product.mp hab
      refine le_trans (card_le_card ?_) (h (a+b)).le
      rintro ⟨c,d⟩ hcd
      obtain ⟨hcd,h2⟩ := mem_filter.mp hcd
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      exact mem_pairs.mpr ⟨hc,hd,he c hc d hd a ha b hb' (h2.trans h1.symm)⟩
    · simp [not_nonempty_iff_eq_empty.mp hn]
  calc
    _ = p.card := by rw [sq]; exact (card_product _ _).symm
    _ = _ := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _i ∈ range (2*m), 2^(s+1) := sum_le_sum fun n _ => hs n
    _ = _ := by simp

def coeff (s : ℕ) : ℝ := √(4 * 2^(s+1) : ℝ)

lemma coeff_pos (s : ℕ) : 0 < coeff s := by unfold coeff; positivity

lemma coeff_square (s : ℕ) : coeff s ^ 2 = 4 * 2^(s+1) :=
  Real.sq_sqrt (by positivity)

lemma card_scale (h : A.card^2 ≤ 2*m*2^(s+1)) :
    (A.card : ℝ) ≤ coeff s * √(m:ℝ) := by
  have he : (A.card:ℝ)^2 ≤ 2 * (m:ℝ) * 2^(s+1) := by exact_mod_cast h
  have hh : 0 ≤ coeff s := (coeff_pos s).le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,coeff_square,Real.sq_sqrt (by positivity)]
  nlinarith only [he,show 0 ≤ (m:ℝ) * 2^(s+1) by positivity]

lemma full_card (h : Bounded A s) (ha : InRange A n) : (A.card:ℝ) ≤ coeff s * √(n:ℝ) :=
  card_scale (bounded_codes (e := id) h ha (fun _ _ _ _ _ _ _ _ hv => hv))

lemma row_card (h : Bounded A s) (hm : 0 < m) (t u : ℕ) :
    ((fibre A (hi m t) u).card:ℝ) ≤ coeff s * √(m:ℝ) := by
  refine card_scale (bounded_codes (e := lo m t) (h.subset (fibre_sub ..))
    (fun _ _ => Nat.mod_lt _ hm) ?_)
  have he (x : ℕ) (hx : x ∈ fibre A (hi m t) u) : m * u + lo m t x = x+t := by
    rw [← (fibre_spec.mp hx).2,read_off]
  intro a ha b hb c hc d hd hh
  have e1 := he _ ha
  have e2 := he _ hb
  have e3 := he _ hc
  have e4 := he _ hd
  omega

lemma col_card (h : Bounded A s) (ha : InRange A n) (hm : 0 < m) (hmn : m ≤ n) (t u : ℕ) :
    ((fibre A (lo m t) u).card:ℝ) * √(m:ℝ) ≤ coeff s * √(n:ℝ) := by
  let B := fibre A (lo m t) u
  have hs : B.card^2 ≤ 2*(n/m+1)*2^(s+1) := by
    refine bounded_codes (e := fun z => z/m) (h.subset (fibre_sub ..))
      (fun a hh => Nat.lt_succ_of_le (Nat.div_le_div_right (ha _ (fibre_sub _ _ _ hh)).le)) ?_
    intro a ha b hb c hc d hd hh
    have hx (x y : ℕ) (hx : x ∈ B) (hy : y ∈ B) : x%m = y%m :=
      Nat.ModEq.add_right_cancel' t ((fibre_spec.mp hx).2.trans (fibre_spec.mp hy).2.symm)
    have e1 := congrArg (m * ·) (show a/m+b/m = c/m+d/m from hh)
    simp only [Nat.mul_add] at e1
    have h1 := Nat.div_add_mod a m
    have h2 := Nat.div_add_mod b m
    have h3 := Nat.div_add_mod c m
    have h4 := Nat.div_add_mod d m
    have h5 := hx _ _ ha hc
    have h6 := hx _ _ hb hd
    omega
  have hcard : B.card^2 * m ≤ 4*2^(s+1)*n := by
    have hh : (n/m + 1)*m ≤ 2*n := by rw [add_mul,one_mul]; have := Nat.div_mul_le_self n m; omega
    calc
      _ ≤ 2*(n/m+1)*2^(s+1)*m := Nat.mul_le_mul_right m hs
      _ = 2*2^(s+1)*((n/m+1)*m) := by ring
      _ ≤ 2*2^(s+1)*(2*n) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  have hp := coeff_pos s
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,coeff_square,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact_mod_cast hcard

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {M T : ℕ → ℕ} {f g : ℕ → ℕ → ℝ} {q : ℝ}

def freq (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ := (fibre A f y).card

lemma freq_nonneg (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : 0 ≤ freq A f y :=
  Nat.cast_nonneg _

lemma freq_pos {x : ℕ} (hx : x ∈ A) (f : ℕ → ℕ) : 0 < freq A f (f x) := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,fibre_spec.mpr ⟨hx,rfl⟩⟩)

lemma freq_sum (A : Finset ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ A.image f, freq A f y = (A.card:ℝ) := by
  unfold freq fibre
  exact_mod_cast (card_eq_sum_card_image f A).symm

def upper (A : Finset ℕ) (s : ℕ) (M T : ℕ → ℕ) (i y : ℕ) :=
  freq A (hi (M (i+1)) (T i)) y / (coeff s * √(M (i+1):ℝ))

def lower (A : Finset ℕ) (n s : ℕ) (M T : ℕ → ℕ) (i x : ℕ) :=
  freq A (lo (M (i+1)) (T i)) x * √(M (i+1):ℝ) / (coeff s * √(n:ℝ))

lemma normal_weights (h : Bounded A s) (ha : InRange A n) (hn : 0 < n)
    (hs : Spaced M s q) (hq : 1 ≤ q) (hle : M s ≤ n) (T : ℕ → ℕ) :
    Admissible A M T (upper A s M T) (lower A n s M T) s := by
  intro i hi
  have hm := (hs.2 i hi).1
  have hp := coeff_pos s
  have h0 : 0 < coeff s * √(n:ℝ) := by positivity
  refine ⟨?_,?_,?_⟩
  · intro y
    exact ⟨div_nonneg (freq_nonneg ..) (by positivity),
      (div_le_one (by positivity : 0 < coeff s * √(M (i+1):ℝ))).mpr (row_card h hm _ _)⟩
  · intro x
    exact ⟨div_nonneg (mul_nonneg (freq_nonneg ..) (by positivity)) h0.le,
      (div_le_one h0).mpr (col_card h ha hm ((hs.mono hq hi le_rfl).trans hle) _ _)⟩
  unfold lower
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← sum_mul, freq_sum,← div_eq_mul_inv,div_le_iff₀ h0,mul_comm (√(M (i+1):ℝ))]
  exact mul_le_mul_of_nonneg_right (full_card h ha) (Real.sqrt_nonneg _)

lemma normal_mass (hs : Spaced M s q) (A : Finset ℕ) (T : ℕ → ℕ) :
    rowMass A M T (upper A s M T) s = s * ((A.card:ℝ)/coeff s) := by
  have hp := coeff_pos s
  unfold rowMass upper
  have eq : s * ((A.card:ℝ)/coeff s) = ∑ _i ∈ range s, ((A.card:ℝ)/coeff s) := by simp
  rw [eq]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,freq_sum]
  have hm := (hs.2 i (mem_range.mp hi)).1
  have hx : 0 < √(M (i+1):ℝ) := by positivity
  field_simp

def joint (A : Finset ℕ) (n s : ℕ) (M T : ℕ → ℕ) (a : ℕ) :=
  testWeight M T (upper A s M T) (lower A n s M T) s a

theorem joint_bound (h : Bounded A s) (ha : InRange A n) (hn : 0 < n)
    (hs : Spaced M s q) (hq : 1 ≤ q) (ht : q * √(M s:ℝ) ≤ √(n:ℝ)) (T : ℕ → ℕ) :
    q * (∑ a ∈ A, joint A n s M T a) ≤ (s+1:ℝ) * √(n:ℝ) := by
  have hle : M s ≤ n := by
    have hh := (le_mul_of_one_le_left (Real.sqrt_nonneg (M s:ℝ)) hq).trans ht
    exact_mod_cast (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg n)).mp hh
  have hx := product_estimate h hs hq (normal_weights h ha hn hs hq hle T)
  rw [normal_mass hs] at hx
  refine hx.trans ?_
  rw [add_mul,one_mul,add_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ht
  rw [div_le_iff₀ (coeff_pos s),mul_comm]
  exact full_card h ha

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {M T : ℕ → ℕ} {f g : ℕ → ℕ → ℝ} {q : ℝ}

/-- Pointwise information and its average, in nats, for the uniform distribution on A. -/
def infoAt (A : Finset ℕ) (m t a : ℕ) : ℝ :=
  Real.log ((A.card:ℝ) / (freq A (hi m t) (hi m t a) * freq A (lo m t) (lo m t a)))

def info (A : Finset ℕ) (m t : ℕ) : ℝ :=
  (∑ a ∈ A, infoAt A m t a) / (A.card:ℝ)

lemma normalized_factor (M T : ℕ → ℕ) (i a n s : ℕ) (A : Finset ℕ) (hm : 0 < M (i+1)) :
    upper A s M T i (hi (M (i+1)) (T i) a) *
      lower A n s M T i (lo (M (i+1)) (T i) a) =
    freq A (hi (M (i+1)) (T i)) (hi (M (i+1)) (T i) a) *
      freq A (lo (M (i+1)) (T i)) (lo (M (i+1)) (T i) a) / (coeff s ^ 2 * √(n:ℝ)) := by
  unfold upper lower
  have hx : 0 < √(M (i+1):ℝ) := by positivity
  rw [div_mul_div_comm,show coeff s * √(M (i+1):ℝ) * (coeff s * √(n:ℝ)) =
      coeff s ^ 2 * √(n:ℝ) * √(M (i+1):ℝ) by ring,← mul_assoc, mul_div_mul_right _ _ hx.ne']

lemma joint_pos (hs : Spaced M s q) (T : ℕ → ℕ) (hn : 0 < n) (ha : a ∈ A) :
    0 < joint A n s M T a := by
  unfold joint testWeight
  refine prod_pos fun i hi => ?_
  rw [normalized_factor M T i a n s A (hs.2 _ (mem_range.mp hi)).1]
  have hp := coeff_pos s
  exact div_pos (mul_pos (freq_pos ha _) (freq_pos ha _)) (by positivity)

lemma joint_log (hs : Spaced M s q) (T : ℕ → ℕ) (hn : 0 < n) (ha : a ∈ A) :
    Real.log (joint A n s M T a) =
    -(s:ℝ) * Real.log (coeff s ^ 2 * √(n:ℝ) / A.card) -
      ∑ i ∈ range s, infoAt A (M (i+1)) (T i) a := by
  have hk : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨_,ha⟩)).ne'
  have hp := coeff_pos s
  have hc : coeff s ^ 2 * √(n:ℝ) ≠ 0 := by positivity
  have hx : -(s:ℝ) * Real.log (coeff s ^ 2 * √(n:ℝ) / A.card) =
      ∑ _i ∈ range s, -Real.log (coeff s ^ 2 * √(n:ℝ) / A.card) := by simp
  unfold joint testWeight
  rw [hx,← sum_sub_distrib,Real.log_prod]
  · refine sum_congr rfl fun i hi => ?_
    rw [normalized_factor M T i a n s A (hs.2 _ (mem_range.mp hi)).1,infoAt,
      Real.log_div (mul_pos (freq_pos ha _) (freq_pos ha _)).ne' hc,
      Real.log_div hc hk, Real.log_div hk (mul_pos (freq_pos ha _) (freq_pos ha _)).ne']
    ring
  · intro i hi
    rw [normalized_factor M T i a n s A (hs.2 _ (mem_range.mp hi)).1]
    exact div_ne_zero (mul_pos (freq_pos ha _) (freq_pos ha _)).ne' hc

lemma average_log (w : ℕ → ℝ) (hk : 0 < (A.card:ℝ)) (hw : ∀ a ∈ A, 0 < w a)
    {B : ℝ} (hb : 0 < B) (hq : 0 < q) (hs : q * (∑ a ∈ A, w a) ≤ B) :
    Real.log q + (∑ a ∈ A, Real.log (w a)) / A.card ≤ Real.log (B / A.card) := by
  have hx (a : ℕ) (ha : a ∈ A) : Real.log q + Real.log (w a) - Real.log (B / A.card) ≤
      q * w a * (A.card/B) - 1 := by
    rw [← Real.log_mul hq.ne' (hw a ha).ne',← Real.log_div (mul_pos hq (hw a ha)).ne'
      (div_pos hb hk).ne',div_div_eq_mul_div,← mul_div_assoc]
    exact Real.log_le_sub_one_of_pos (by have := hw a ha; positivity)
  have hy := sum_le_sum hx
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum] at hy
  simp only [sum_const,nsmul_eq_mul,mul_one] at hy
  have ht : q * (∑ a ∈ A, w a) * (A.card/B) ≤ A.card := by
    apply le_trans (mul_le_mul_of_nonneg_right hs (div_pos hk hb).le)
    rw [mul_div_cancel₀ _ hb.ne']
  apply le_of_mul_le_mul_left _ hk
  rw [mul_add,mul_div_cancel₀ _ hk.ne']
  linarith only [ht,hy]

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {M T : ℕ → ℕ} {f g : ℕ → ℕ → ℝ} {q : ℝ}

lemma average_joint (hs : Spaced M s q) (T : ℕ → ℕ) (hn : 0 < n)
    (hk : 0 < (A.card:ℝ)) :
    (∑ a ∈ A, Real.log (joint A n s M T a)) / A.card =
      -(s:ℝ) * Real.log (coeff s ^ 2 * √(n:ℝ) / A.card) -
        ∑ i ∈ range s, info A (M (i+1)) (T i) := by
  have hx := sum_congr (s₁ := A) rfl (fun a ha => joint_log hs T hn ha)
  rw [hx,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ hk.ne',sum_comm]
  unfold info
  simp_rw [div_eq_mul_inv,← sum_mul]

/-- A lower bound for the total mutual information in s independent choices of
modulus and translation. Information is measured in natural logarithms. -/
theorem information_bound (h : Bounded A s) (ha : InRange A n) (hn : 0 < n)
    (hk : A.Nonempty) (hs : Spaced M s q) (hq : 1 ≤ q)
    (ht : q * √(M s:ℝ) ≤ √(n:ℝ)) (T : ℕ → ℕ) :
    Real.log q - Real.log (((s:ℝ)+1) * √(n:ℝ) / A.card) -
      (s:ℝ) * Real.log (4 * 2^(s+1) * √(n:ℝ) / A.card) ≤
      ∑ i ∈ range s, info A (M (i+1)) (T i) := by
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hk)
  have hx := average_log _ hp (fun _ he => joint_pos hs T hn he)
    (by positivity) (by linarith : 0 < q) (joint_bound h ha hn hs hq ht T)
  rw [average_joint hs T hn hp,coeff_square] at hx
  linarith only [hx]

theorem green_structure (h : ∀ r, (unordered A r).card < 2^s)
    (ha : InRange A n) (hn : 0 < n) (hk : A.Nonempty)
    (hs : Spaced M s q) (hq : 1 ≤ q)
    (ht : q * √(M s:ℝ) ≤ √(n:ℝ)) (T : ℕ → ℕ) :
    Real.log q - Real.log (((s:ℝ)+1) * √(n:ℝ) / A.card) -
      (s:ℝ) * Real.log (4 * 2^(s+1) * √(n:ℝ) / A.card) ≤
      ∑ i ∈ range s, info A (M (i+1)) (T i) :=
  information_bound (of_unordered h) ha hn hk hs hq ht T

/-- In particular, any two well separated cuts in a dense B₂[2] or B₂[3]
set must carry large mutual information in total. -/
theorem two_cuts (h : ∀ r, (unordered A r).card ≤ 3)
    (ha : InRange A n) (hn : 0 < n) (hk : A.Nonempty)
    (hm : 0 < m) (hl : 0 < l) (hq : 1 ≤ q) (h1 : q^4 ≤ √(m:ℝ))
    (h2 : q^2 * √(m:ℝ) ≤ √(l:ℝ)) (h3 : q * √(l:ℝ) ≤ √(n:ℝ)) (t u : ℕ) :
    Real.log q - Real.log (3 * √(n:ℝ) / A.card) -
      2 * Real.log (32 * √(n:ℝ) / A.card) ≤ info A m t + info A l u := by
  let M := fun i : ℕ => if i = 0 then 1 else if i=1 then m else l
  let T := fun i : ℕ => if i = 0 then t else u
  have hs : Spaced M 2 q := by
    refine ⟨rfl,fun i hi => ?_⟩
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · norm_num [M,hm,h1]
    · norm_num [M,hl,h2]
  have hh (r : ℕ) : (unordered A r).card < 2^2 := Nat.lt_succ_of_le (h r)
  have hx := green_structure hh ha hn hk hs hq h3 T
  norm_num [sum_range_succ,M,T] at hx
  linarith only [hx]

end DigitCuts
end

/-! # V. Subsets chosen separately at each cut -/

noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {q : ℝ} {H I J U : Finset ℕ} {M T : ℕ → ℕ}

def cost (w : ℕ → ℝ) (i : ℕ) := -Real.log (w i)
def fee (q : ℝ) (w : ℕ → ℝ) (I : Finset ℕ) := q * ∏ i ∈ I, w i

lemma fee_pos {w : ℕ → ℝ} (hq : 1 ≤ q) (hw : ∀ i ∈ I, 0 < w i) :
    0 ≤ fee q w I := mul_nonneg (by linarith) (prod_nonneg fun i hi => (hw i hi).le)

lemma cover_fee {w : ℕ → ℝ} (hq : 1 ≤ q) (hw : ∀ i ∈ I, 0 < w i) :
    Real.log q ≤ (∑ i ∈ I, cost w i) + fee q w I := by
  have hp : 0 < q := by linarith
  have hv : 0 < ∏ i ∈ I, w i := prod_pos hw
  have hh := Real.log_le_sub_one_of_pos (mul_pos hp hv)
  rw [Real.log_mul hp.ne' hv.ne',Real.log_prod (fun i hi => (hw i hi).ne')] at hh
  unfold cost fee
  rw [sum_neg_distrib]
  linarith only [hh]

lemma charge (hs : 0 < s) (hq : 1 ≤ q) (w : ℕ → ℝ)
    (hw : ∀ i ∈ U, 0 < w i ∧ w i ≤ 1) :
    (U.card:ℝ)*Real.log q ≤ ((s-1:ℕ):ℝ)*Real.log q +
      s * ((∑ i ∈ U, cost w i) + ∑ I ∈ powersetCard s U, fee q w I) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hv (I : Finset ℕ) (hi : I ∈ powersetCard s U) : 0 ≤ fee q w I :=
      fee_pos hq (fun j hj => (hw j ((mem_powersetCard.mp hi).1 hj)).1)
    by_cases hu : s ≤ U.card
    · obtain ⟨I,hI,hc⟩ := exists_subset_card_eq hu
      have hn : I.Nonempty := card_pos.mp (hc.symm ▸ hs)
      have hsub : U \ I ⊂ U := by
        refine ⟨sdiff_subset,fun h => ?_⟩
        obtain ⟨i,hi⟩ := hn
        exact (mem_sdiff.mp (h (hI hi))).2 hi
      have hprev := ih _ hsub (fun i hi => hw i (sdiff_subset hi))
      have hmem : I ∈ powersetCard s U := mem_powersetCard.mpr ⟨hI,hc⟩
      have hres : powersetCard s (U \ I) ⊆ (powersetCard s U).erase I := by
        intro J hj
        refine mem_erase.mpr ⟨?_,powersetCard_mono sdiff_subset hj⟩
        rintro rfl
        obtain ⟨i,hi⟩ := hn
        exact (mem_sdiff.mp ((mem_powersetCard.mp hj).1 hi)).2 hi
      have hm := sum_le_sum_of_subset_of_nonneg hres
        (fun J hj _ => hv _ (mem_erase.mp hj).2)
      have hx := cover_fee hq (I := I) (w := w) (fun j hj => (hw j (hI hj)).1)
      have hc' : ((U \ I).card:ℝ) = U.card - (s:ℝ) := by
        rw [card_sdiff_of_subset hI,hc,Nat.cast_sub hu]
      rw [hc',sum_sdiff_eq_sub hI] at hprev
      rw [← sum_erase_add _ (fee q w) hmem]
      linarith only [hprev,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg s : (0:ℝ) ≤ s),
        mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    · apply le_add_of_le_of_nonneg
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show U.card ≤ s-1 by omega))
          (Real.log_nonneg hq)
      · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
          (sum_nonneg fun i hi => neg_nonneg.mpr (Real.log_nonpos
            (hw i hi).1.le (hw i hi).2)) (sum_nonneg hv))

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {q : ℝ} {H I J U : Finset ℕ} {M T : ℕ → ℕ}

/-- H is a set of moduli. The choice of translation at m is T m. -/
def Separated (H : Finset ℕ) (n s : ℕ) (q : ℝ) : Prop :=
  (∀ m ∈ H, 0 < m ∧ q^(2^s : ℕ) ≤ √(m:ℝ) ∧ q * √(m:ℝ) ≤ √(n:ℝ)) ∧
    ∀ m ∈ H, ∀ l ∈ H, m < l → q^(2^s : ℕ) * √(m:ℝ) ≤ √(l:ℝ)

lemma Separated.le (h : Separated H n s q) (hq : 1 ≤ q) (hm : m ∈ H) : m ≤ n := by
  have h1 := (le_mul_of_one_le_left (Real.sqrt_nonneg (m:ℝ)) hq).trans (h.1 m hm).2.2
  exact_mod_cast (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg n)).mp h1

def enum (I : Finset ℕ) (hc : I.card = s) (i : ℕ) : ℕ :=
  if h : i < s then I.orderEmbOfFin hc ⟨i,h⟩ else 1

lemma enum_mem (hc : I.card = s) (hi : i < s) : enum I hc i ∈ I := by
  rw [enum,dif_pos hi]
  exact orderEmbOfFin_mem ..

lemma enum_mono (hc : I.card = s) (hij : i < j) (hj : j < s) :
    enum I hc i < enum I hc j := by
  rw [enum,dif_pos (hij.trans hj),enum,dif_pos hj]
  exact (I.orderEmbOfFin hc).strictMono hij

def grid (I : Finset ℕ) (hc : I.card = s) : ℕ → ℕ
  | 0 => 1
  | i+1 => enum I hc i

lemma selected_grid (h : Separated H n s q) (hq : 1 ≤ q) (hi : I ⊆ H)
    (hc : I.card = s) : Spaced (grid I hc) s q := by
  refine ⟨rfl,fun j hj => ?_⟩
  have hu := h.1 _ (hi (enum_mem hc hj))
  refine ⟨hu.1,?_⟩
  cases j with
  | zero => simpa [grid] using hu.2.1
  | succ j =>
    change q ^ (2^(s-(j+1)):ℕ) * √(enum I hc j : ℝ) ≤ √(enum I hc (j+1) : ℝ)
    refine le_trans ?_ (h.2 _ (hi (enum_mem hc (by omega : j<s))) _
      (hi (enum_mem hc hj)) (enum_mono hc (by omega) hj))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))) (Real.sqrt_nonneg _)

lemma enum_prod (hc : I.card = s) (w : ℕ → ℝ) :
    ∏ i ∈ range s, w (enum I hc i) = ∏ m ∈ I, w m := by
  have hinj : Set.InjOn (enum I hc) (range s : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((enum_mono hc h (mem_range.mp hj)).ne he)
    · exact h
    · exact False.elim ((enum_mono hc h (mem_range.mp hi)).ne he.symm)
  have he : (range s).image (enum I hc) = I := by
    apply eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact enum_mem hc (mem_range.mp hi)
    rw [card_image_of_injOn hinj,card_range,hc]
  exact (prod_image (f := w) hinj).symm.trans (congrArg (fun F => ∏ i ∈ F, w i) he)

def pointWeight (A : Finset ℕ) (n s : ℕ) (T : ℕ → ℕ) (a m : ℕ) : ℝ :=
  freq A (hi m (T m)) (hi m (T m) a) * freq A (lo m (T m)) (lo m (T m) a) /
    (coeff s ^ 2 * √(n:ℝ))

lemma select_bound (h : Bounded A s) (ha : InRange A n) (hn : 0 < n) (hs : 0 < s)
    (hh : Separated H n s q) (hq : 1 ≤ q) (T : ℕ → ℕ) (hi : I ∈ powersetCard s H) :
    ∑ a ∈ A, fee q (pointWeight A n s T a) I ≤ (s+1:ℝ) * √(n:ℝ) := by
  obtain ⟨hi,hc⟩ := mem_powersetCard.mp hi
  have hg := selected_grid hh hq hi hc
  have ht : q * √(grid I hc s:ℝ) ≤ √(n:ℝ) := by
    have hm : grid I hc s = enum I hc (s-1) := by
      cases s with
      | zero => omega
      | succ l => rfl
    rw [hm]
    exact (hh.1 _ (hi (enum_mem hc (by omega)))).2.2
  have he (a : ℕ) :
      joint A n s (grid I hc) (T ∘ enum I hc) a = ∏ m ∈ I, pointWeight A n s T a m := by
    rw [← enum_prod hc, joint,testWeight]
    apply prod_congr rfl
    intro j hj
    rw [normalized_factor _ _ _ _ _ _ _ (hg.2 _ (mem_range.mp hj)).1]
    rfl
  unfold fee
  rw [← mul_sum]
  have hr := joint_bound h ha hn hg hq ht (T ∘ enum I hc)
  simp_rw [he] at hr
  exact hr

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {q : ℝ} {H I J U : Finset ℕ} {M T : ℕ → ℕ}

lemma point_pos (hn : 0 < n) (ha : a ∈ A) (s : ℕ) (T : ℕ → ℕ) (m : ℕ) :
    0 < pointWeight A n s T a m := by
  have hp := coeff_pos s
  exact div_pos (mul_pos (freq_pos ha _) (freq_pos ha _)) (by positivity)

lemma point_le (h : Bounded A s) (ha : InRange A n) (hn : 0 < n)
    (hm : 0 < m) (hmn : m ≤ n) (T : ℕ → ℕ) (a : ℕ) : pointWeight A n s T a m ≤ 1 := by
  have hp := coeff_pos s
  unfold pointWeight freq
  apply (div_le_one (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right (row_card h hm _ _) (Nat.cast_nonneg _)).trans ?_
  have h1 := col_card h ha hm hmn (T m) (lo m (T m) a)
  rw [mul_assoc,mul_comm (√(m:ℝ)),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hp.le

lemma point_mono (hb : B ⊆ A) (n s : ℕ) (T : ℕ → ℕ) (a m : ℕ) :
    pointWeight B n s T a m ≤ pointWeight A n s T a m := by
  unfold pointWeight freq fibre
  gcongr

def deficit (B : Finset ℕ) (n s m t : ℕ) : ℝ :=
  B.card * (info B m t + Real.log (4 * 2^(s+1) * √(n:ℝ) / B.card))

lemma point_log (ha : a ∈ A) (hn : 0 < n) (s : ℕ) (T : ℕ → ℕ) (m : ℕ) :
    cost (pointWeight A n s T a) m =
      infoAt A m (T m) a + Real.log (4 * 2^(s+1) * √(n:ℝ) / A.card) := by
  have hk : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha⟩)
  have hc : 0 < (4:ℝ) * 2^(s+1) * √(n:ℝ) := by positivity
  have hf := mul_pos (freq_pos ha (hi m (T m))) (freq_pos ha (lo m (T m)))
  unfold cost pointWeight infoAt
  rw [coeff_square,Real.log_div hf.ne' hc.ne',Real.log_div hk.ne' hf.ne',
    Real.log_div hc.ne' hk.ne']
  ring

lemma deficit_sum (A : Finset ℕ) (hn : 0 < n) (s : ℕ) (T : ℕ → ℕ) (m : ℕ) :
    ∑ a ∈ A, cost (pointWeight A n s T a) m = deficit A n s m (T m) := by
  by_cases hu : A.Nonempty
  · have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
    rw [sum_congr (s₁ := A) rfl (fun _ ha => point_log ha hn s T m),
      sum_add_distrib,sum_const,nsmul_eq_mul,deficit,info,mul_add,mul_div_cancel₀ _ hp.ne']
  · simp [not_nonempty_iff_eq_empty.mp hu,deficit]

lemma deficit_le (hb : B ⊆ A) (hn : 0 < n) (s : ℕ) (T : ℕ → ℕ) (m : ℕ) :
    ∑ a ∈ B, cost (pointWeight A n s T a) m ≤ deficit B n s m (T m) := by
  rw [← deficit_sum B hn s T m]
  exact sum_le_sum fun a ha => neg_le_neg (Real.log_le_log
    (point_pos hn ha _ _ _) (point_mono hb _ _ _ _ _))

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {q : ℝ} {H I J U : Finset ℕ} {M T : ℕ → ℕ}
variable {S : ℕ → Finset ℕ}

def marks (H : Finset ℕ) (S : ℕ → Finset ℕ) (a : ℕ) := H.filter fun m => a ∈ S m

lemma sum_marks (hh : ∀ m ∈ H, S m ⊆ A) (w : ℕ → ℕ → ℝ) :
    ∑ a ∈ A, ∑ m ∈ marks H S a, w a m = ∑ m ∈ H, ∑ a ∈ S m, w a m := by
  simp only [marks,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hh m hm)]

lemma marks_size (hh : ∀ m ∈ H, S m ⊆ A) :
    ∑ a ∈ A, ((marks H S a).card : ℝ) = ∑ m ∈ H, ((S m).card:ℝ) := by
  simpa using sum_marks hh (fun _ _ => 1)

lemma all_fees (h : Bounded A s) (ha : InRange A n) (hn : 0 < n) (hs : 0 < s)
    (hh : Separated H n s q) (hq : 1 ≤ q) (T : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    ∑ a ∈ A, ∑ I ∈ powersetCard s (marks H S a), fee q (pointWeight A n s T a) I ≤
      (H.card.choose s : ℝ) * (((s:ℝ)+1) * √(n:ℝ)) := by
  calc
    _ ≤ ∑ a ∈ A, ∑ I ∈ powersetCard s H, fee q (pointWeight A n s T a) I := by
      refine sum_le_sum fun a hx => sum_le_sum_of_subset_of_nonneg
        (powersetCard_mono (filter_subset _ _)) ?_
      exact fun I _ _ => fee_pos hq (fun _ _ => point_pos hn hx _ _ _)
    _ = ∑ I ∈ powersetCard s H, ∑ a ∈ A, fee q (pointWeight A n s T a) I := sum_comm
    _ ≤ ∑ _I ∈ powersetCard s H, ((s:ℝ)+1) * √(n:ℝ) :=
      sum_le_sum fun _ hi => select_bound h ha hn hs hh hq T hi
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]

/-- Each modulus may have its own subset and its own translation. The error only
sees the number of s-subsets of the moduli. -/
theorem packing (h : Bounded A s) (ha : InRange A n) (hn : 0 < n) (hs : 0 < s)
    (hh : Separated H n s q) (hq : 1 ≤ q) (T : ℕ → ℕ) (hS : ∀ m ∈ H, S m ⊆ A) :
    (∑ m ∈ H, ((S m).card:ℝ)) * Real.log q ≤
      A.card * (((s-1:ℕ):ℝ) * Real.log q) +
      s * ((∑ m ∈ H, deficit (S m) n s m (T m)) +
        H.card.choose s * (((s:ℝ)+1) * √(n:ℝ))) := by
  have hx (a : ℕ) (hx : a ∈ A) := charge (U := marks H S a) hs hq
    (pointWeight A n s T a) (fun m hm => by
      have hi := (mem_filter.mp hm).1
      exact ⟨point_pos hn hx s T m,point_le h ha hn (hh.1 m hi).1 (hh.le hq hi) _ _⟩)
  have hb := sum_le_sum hx
  rw [← sum_mul,marks_size hS, sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_add_distrib,sum_marks hS (fun a m => cost (pointWeight A n s T a) m)] at hb
  apply hb.trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (sum_le_sum fun m hm => deficit_le (hS m hm) hn s T m)
    (all_fees h ha hn hs hh hq T S)) (Nat.cast_nonneg _)) _

theorem packing_unordered (h : ∀ r, (unordered A r).card < 2^s)
    (ha : InRange A n) (hn : 0 < n) (hs : 0 < s)
    (hh : Separated H n s q) (hq : 1 ≤ q) (T : ℕ → ℕ) (hS : ∀ m ∈ H, S m ⊆ A) :
    (∑ m ∈ H, ((S m).card:ℝ)) * Real.log q ≤
      A.card * (((s-1:ℕ):ℝ) * Real.log q) +
      s * ((∑ m ∈ H, deficit (S m) n s m (T m)) +
        H.card.choose s * (((s:ℝ)+1) * √(n:ℝ))) :=
  packing (of_unordered h) ha hn hs hh hq T hS

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {q : ℝ} {H I J U : Finset ℕ} {M T : ℕ → ℕ}
variable {S : ℕ → Finset ℕ}

def overhead (s : ℕ) : ℝ := 4 * 2^(s+1)

lemma deficit_bound (B : Finset ℕ) (hn : 0 < n) (s m t : ℕ) :
    deficit B n s m t ≤ B.card * info B m t + overhead s * √(n:ℝ) := by
  unfold deficit overhead
  rw [mul_add]
  apply add_le_add_right
  by_cases hv : B.Nonempty
  · have hk : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hv)
    have hp : 0 < 4 * (2:ℝ)^(s+1) * √(n:ℝ) / B.card := by positivity
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hk.le).trans ?_
    rw [mul_sub,mul_div_cancel₀ _ hk.ne']
    exact sub_le_self _ (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
    positivity

theorem volume_bound (h : ∀ r, (unordered A r).card < 2^s)
    (ha : InRange A n) (hn : 0 < n) (hs : 0 < s)
    (hh : Separated H n s q) (hq : 1 ≤ q) (T : ℕ → ℕ) (hS : ∀ m ∈ H, S m ⊆ A) :
    ((∑ m ∈ H, ((S m).card:ℝ)) - ((s-1:ℕ):ℝ)*A.card) * Real.log q ≤
      s * ((∑ m ∈ H, (S m).card * info (S m) m (T m)) +
        (H.card * overhead s + H.card.choose s * ((s:ℝ)+1)) * √(n:ℝ)) := by
  have he := packing_unordered h ha hn hs hh hq T hS
  have hx := sum_le_sum (s := H) (fun m _ => deficit_bound (S m) hn s m (T m))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hx
  linarith only [he,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg s : (0:ℝ) ≤ s)]

/-- A common part of s chosen sets is charged only once at each modulus. -/
theorem overlap_bound (h : ∀ r, (unordered A r).card < 2^s)
    (ha : InRange A n) (hn : 0 < n) (hs : 0 < s)
    (hh : Separated H n s q) (hq : 1 ≤ q) (T : ℕ → ℕ)
    (hc : H.card = s) (hS : ∀ m ∈ H, S m ⊆ A) (hb : ∀ m ∈ H, B ⊆ S m) :
    B.card * Real.log q ≤
      (∑ m ∈ H, (S m).card * info (S m) m (T m)) +
        (s * overhead s + ((s:ℝ)+1)) * √(n:ℝ) := by
  have h0 := of_unordered h
  obtain ⟨m,hm⟩ := card_pos.mp (hc.symm ▸ hs)
  have hba := (hb _ hm).trans (hS _ hm)
  have he (a : ℕ) (hx : a ∈ B) := cover_fee (I := H) hq
    (w := pointWeight A n s T a) (fun _ _ => point_pos hn (hba hx) _ _ _)
  have ht := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_comm] at ht
  have hd (m : ℕ) (hm : m ∈ H) :
      ∑ a ∈ B, cost (pointWeight A n s T a) m ≤
        (S m).card * info (S m) m (T m) + overhead s * √(n:ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (hb _ hm) ?_)
      ((deficit_le (hS _ hm) hn s T m).trans (deficit_bound (S m) hn s m (T m)))
    exact fun a ha' _ => neg_nonneg.mpr (Real.log_nonpos
      (point_pos hn (hS _ hm ha') _ _ _).le (point_le h0 ha hn
        (hh.1 m hm).1 (hh.le hq hm) _ _))
  have hr := sum_le_sum hd
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hc] at hr
  have hx := select_bound h0 ha hn hs hh hq T
    (mem_powersetCard.mpr ⟨Subset.refl H,hc⟩)
  have hy := (sum_le_sum_of_subset_of_nonneg hba (fun a h' _ =>
    fee_pos (I := H) hq (w := pointWeight A n s T a)
      (fun _ _ => point_pos hn h' _ _ _))).trans hx
  linarith only [ht,hr,hy]

end DigitCuts
end

/-! # VI. Sharpness via products of Sidon alphabets -/

noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {X Y Z : Finset ℕ} {x y z c d : ℕ}

def pack (m : ℕ) (X Y : Finset ℕ) :=
  (X ×ˢ Y).image fun p => p.1 + m*p.2

lemma mem_pack : a ∈ pack m X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x + m*y = a := by
  simp [pack,and_assoc]

lemma unpack (hx : x < m) (y : ℕ) :
    hi m 0 (x+m*y) = y ∧ lo m 0 (x+m*y) = x := by
  have hm : 0 < m := by omega
  simp only [lo,hi,add_zero,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,and_self]

lemma pack_range (hx : InRange X m) (hy : InRange Y n) :
    InRange (pack m X Y) (m*n) := by
  intro a ha
  obtain ⟨x,h1,y,h2,rfl⟩ := mem_pack.mp ha
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left m (hy y h2))
  rw [Nat.mul_succ]
  have := hx x h1
  omega

lemma pack_size (hx : InRange X m) (Y : Finset ℕ) :
    (pack m X Y).card = X.card * Y.card := by
  unfold pack
  rw [card_image_of_injOn,card_product]
  rintro ⟨x,y⟩ ha ⟨u,v⟩ hb he
  change x+m*y = u+m*v at he
  have h1 := unpack (hx x (mem_product.mp ha).1) y
  have h2 := unpack (hx u (mem_product.mp hb).1) v
  rw [he] at h1
  exact Prod.ext (h1.2.symm.trans h2.2) (h1.1.symm.trans h2.1)

lemma digits (hx : InRange X m) (ha : a ∈ pack m X Y) :
    lo m 0 a ∈ X ∧ hi m 0 a ∈ Y := by
  obtain ⟨x,h1,y,h2,rfl⟩ := mem_pack.mp ha
  rw [(unpack (hx x h1) y).1,(unpack (hx x h1) y).2]
  exact ⟨h1,h2⟩

lemma pack_column (hx : InRange X m) (h : x ∈ X) (Y : Finset ℕ) :
    (fibre (pack m X Y) (lo m 0) x).card = Y.card := by
  have he : fibre (pack m X Y) (lo m 0) x = Y.image (fun y => x+m*y) := by
    ext a
    rw [fibre_spec,mem_image]
    constructor
    · rintro ⟨ha,hc⟩
      refine ⟨hi m 0 a,(digits hx ha).2,?_⟩
      have hh := read_off m 0 a
      rw [hc] at hh
      omega
    · rintro ⟨y,hy,rfl⟩
      exact ⟨mem_pack.mpr ⟨x,h,y,hy,rfl⟩,(unpack (hx x h) y).2⟩
  rw [he]
  apply card_image_of_injective
  exact fun u v e => Nat.eq_of_mul_eq_mul_left (show 0 < m from (Nat.zero_le _).trans_lt (hx x h))
    (Nat.add_left_cancel e)

lemma pack_row (hx : InRange X m) (h : y ∈ Y) :
    (fibre (pack m X Y) (hi m 0) y).card = X.card := by
  have he : fibre (pack m X Y) (hi m 0) y = X.image (fun x => x+m*y) := by
    ext a
    rw [fibre_spec,mem_image]
    constructor
    · rintro ⟨ha,hc⟩
      refine ⟨lo m 0 a,(digits hx ha).1,?_⟩
      have hh := read_off m 0 a
      rw [hc] at hh
      omega
    · rintro ⟨x,hx',rfl⟩
      exact ⟨mem_pack.mpr ⟨x,hx',y,h,rfl⟩,(unpack (hx x hx') y).1⟩
  rw [he]
  exact card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)

lemma pack_info (hx : InRange X m) (Y : Finset ℕ) :
    info (pack m X Y) m 0 = 0 := by
  unfold info
  rw [sum_eq_zero,zero_div]
  intro a ha
  obtain ⟨h1,h2⟩ := digits hx ha
  have hc := card_pos.mpr (show (pack m X Y).Nonempty from ⟨a,ha⟩)
  have hp : ((X.card:ℝ)*Y.card) ≠ 0 := by
    rw [← Nat.cast_mul,← pack_size hx]
    exact (Nat.cast_pos.mpr hc).ne'
  unfold infoAt freq
  rw [pack_size hx, pack_column hx h1,pack_row hx h2,Nat.cast_mul,div_self hp,Real.log_one]

lemma pack_assoc (m n : ℕ) (X Y Z : Finset ℕ) :
    pack m X (pack n Y Z) = pack (m*n) (pack m X Y) Z := by
  ext a
  constructor
  · intro h
    obtain ⟨x,hx,v,hv,rfl⟩ := mem_pack.mp h
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_pack.mp hv
    exact mem_pack.mpr ⟨x+m*y,mem_pack.mpr ⟨x,hx,y,hy,rfl⟩,z,hz,by ring⟩
  · intro h
    obtain ⟨v,hv,z,hz,rfl⟩ := mem_pack.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_pack.mp hv
    exact mem_pack.mpr ⟨x,hx,y+n*z,mem_pack.mpr ⟨y,hy,z,hz,rfl⟩,by ring⟩

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {X Y : Finset ℕ} {x y z c d : ℕ}

lemma pack_cap (hX : ∀ x ∈ X, ∀ y ∈ X, x+y < m)
    (h1 : ∀ z, (pairs X z).card ≤ i) (h2 : ∀ z, (pairs Y z).card ≤ j) (n : ℕ) :
    (pairs (pack m X Y) n).card ≤ i*j := by
  let E := (pairs X (lo m 0 n)) ×ˢ (pairs Y (hi m 0 n))
  let F := fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1.1 + m*z.2.1, z.1.2 + m*z.2.2)
  have hs : pairs (pack m X Y) n ⊆ E.image F := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,rfl⟩ := mem_pairs.mp hab
    obtain ⟨x,hx',y,hy,rfl⟩ := mem_pack.mp ha
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_pack.mp hb
    have e := unpack (hX x hx' z hz) (y+w)
    rw [show x+z+m*(y+w)=x+m*y+(z+m*w) by ring] at e
    exact mem_image.mpr ⟨((x,z),(y,w)),mem_product.mpr
      ⟨mem_pairs.mpr ⟨hx',hz,e.2.symm⟩,mem_pairs.mpr ⟨hy,hw,e.1.symm⟩⟩,rfl⟩
  apply le_trans ((card_le_card hs).trans card_image_le)
  unfold E
  rw [card_product]
  exact Nat.mul_le_mul (h1 _) (h2 _)

def words (m : ℕ) (X : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | s+1 => pack m X (words m X s)

lemma words_size (hx : InRange X m) (s : ℕ) : (words m X s).card = X.card^s := by
  induction s with
  | zero => simp [words]
  | succ s ih => rw [words,pack_size hx,ih,pow_succ']

lemma words_range (hx : InRange X m) (s : ℕ) : InRange (words m X s) (m^s) := by
  induction s with
  | zero => simp [InRange,words]
  | succ s ih => rw [words,pow_succ']; exact pack_range hx ih

lemma words_split (m i j : ℕ) (X : Finset ℕ) :
    words m X (i+j) = pack (m^i) (words m X i) (words m X j) := by
  induction i with
  | zero =>
    ext a
    simp [words,mem_pack]
  | succ i ih =>
    rw [Nat.succ_add,words,ih,pack_assoc,pow_succ',words]

lemma words_info (hx : InRange X m) (his : i ≤ s) :
    info (words m X s) (m^i) 0 = 0 := by
  rw [← Nat.add_sub_of_le his, words_split]
  exact pack_info (words_range hx i) _

lemma words_cap (hX : ∀ x ∈ X, ∀ y ∈ X, x+y < m)
    (h1 : ∀ z, (pairs X z).card ≤ 2) (s n : ℕ) :
    (pairs (words m X s) n).card ≤ 2^s := by
  induction s generalizing n with
  | zero =>
    rw [words,pow_zero]
    exact (card_le_card (filter_subset _ _)).trans (by simp)
  | succ s ih => rw [words,pow_succ']; exact pack_cap hX h1 ih n

lemma switch (A : Finset ℕ) (n : ℕ) :
    2*(unordered A n).card ≤ (pairs A n).card+1 := by
  let U := unordered A n
  let V := U.image Prod.swap
  have hv : V.card = U.card := card_image_of_injective _
    (fun _ _ e => Prod.swap_injective e)
  have hs : U ∪ V ⊆ pairs A n := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy,he⟩ := mem_pairs.mp (mem_filter.mp hxy).1
    exact mem_pairs.mpr ⟨hy,hx,by omega⟩
  have he : U ∩ V ⊆ {(n/2,n/2)} := by
    rintro ⟨x,y⟩ h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    obtain ⟨⟨a,b⟩,h,hv⟩ := mem_image.mp hb
    have hl := (mem_filter.mp h).2
    have hn := (mem_pairs.mp h1).2.2
    change (b,a) = (x,y) at hv
    change x ≤ y at h2
    change a ≤ b at hl
    simp only [Prod.mk.injEq] at hv
    exact mem_singleton.mpr (Prod.ext (show x = n/2 by omega) (show y = n/2 by omega))
  have h1 := card_le_card hs
  have h2 := card_le_card he
  rw [card_singleton] at h2
  have h3 := card_union_add_card_inter U V
  change 2*U.card ≤ _
  omega

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

def symbol (p x : ℕ) : ℕ := x^2 % p + 2*p*x
def alphabet (p : ℕ) := (range p).image (symbol p)

lemma symbol_coords {p x : ℕ} (hp : 0 < p) :
    hi (2*p) 0 (symbol p x) = x := by
  exact (unpack (show x^2%p < 2*p by have := Nat.mod_lt (x^2) hp; omega) _).1

lemma symbol_lt {p x : ℕ} (hp : 0 < p) (hx : x < p) :
    symbol p x < 2*p^2 := by
  apply lt_of_lt_of_le (b := 2*p*(x+1))
  · unfold symbol
    rw [Nat.mul_succ]
    have := Nat.mod_lt (x^2) hp
    omega
  · rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_left _ hx

lemma alphabet_size {p : ℕ} (hp : 0 < p) : (alphabet p).card = p := by
  unfold alphabet
  rw [card_image_of_injective,card_range]
  intro a b h
  rw [← symbol_coords (x := a) hp,← symbol_coords (x := b) hp]
  exact congrArg _ h

lemma alphabet_range {p : ℕ} (hp : 0 < p) : InRange (alphabet p) (2*p^2) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact symbol_lt hp (mem_range.mp hx)

lemma alphabet_sum {p : ℕ} (hp : 0 < p) :
    ∀ x ∈ alphabet p, ∀ y ∈ alphabet p, x+y < 4*p^2 := by
  intro x hx y hy
  have h1 := alphabet_range hp x hx
  have h2 := alphabet_range hp y hy
  omega

lemma field_step {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x y z w : ZMod p)
    (hs : x+y=z+w) (ht : x^2+y^2=z^2+w^2) : z=x ∨ z=y := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : (2:ℕ) % p ≠ 0 % p := by rw [Nat.mod_eq_of_lt hp, Nat.zero_mod]; decide
    simpa using mt (ZMod.natCast_eq_natCast_iff' 2 0 p).mp h
  have h : 2*((z-x)*(z-y))=0 := by
    rw [show 2*((z-x)*(z-y)) = (x+y-(z+w))*(x+y-z+w) - (x^2+y^2-(z^2+w^2)) by ring]
    rw [hs,ht,sub_self,sub_self,zero_mul,sub_zero]
  simpa only [sub_eq_zero] using mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)

lemma alphabet_exchange {p : ℕ} [Fact p.Prime] (hp : 2 < p) {c d : ℕ}
    (ha : a ∈ alphabet p) (hb : b ∈ alphabet p) (hc : c ∈ alphabet p) (hd : d ∈ alphabet p)
    (h : a+b=c+d) : c=a ∨ c=b := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨w,_,rfl⟩ := mem_image.mp hd
  have h0 : 0 < p := by omega
  have e (u v : ℕ) : hi (2*p) 0 (symbol p u + symbol p v) = u+v ∧
      lo (2*p) 0 (symbol p u + symbol p v) = u^2%p+v^2%p := by
    rw [show symbol p u + symbol p v = (u^2%p+v^2%p)+2*p*(u+v) by unfold symbol; ring]
    apply unpack
    have := Nat.mod_lt (u^2) h0
    have := Nat.mod_lt (v^2) h0
    omega
  have h1 := e x y
  rw [h] at h1
  have hs := h1.1.symm.trans (e z w).1
  have ht := congrArg (fun r : ℕ => (r:ZMod p)) (h1.2.symm.trans (e z w).2)
  simp only [Nat.cast_add,ZMod.natCast_mod,Nat.cast_pow] at ht
  have he := field_step hp x y z w (by rw [← Nat.cast_add,← Nat.cast_add,hs]) ht
  simp only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp hx),
    Nat.mod_eq_of_lt (mem_range.mp hy),Nat.mod_eq_of_lt (mem_range.mp hz)] at he
  exact he.imp (congrArg _) (congrArg _)

lemma alphabet_cap {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    (pairs (alphabet p) n).card ≤ 2 := by
  by_cases hn : (pairs (alphabet p) n).Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := hn
    obtain ⟨ha,hb,rfl⟩ := mem_pairs.mp hab
    have hs : pairs (alphabet p) (a+b) ⊆ {(a,b),(b,a)} := by
      rintro ⟨c,d⟩ hcd
      obtain ⟨hc,hd,he⟩ := mem_pairs.mp hcd
      have := alphabet_exchange hp ha hb hc hd he.symm
      simp only [mem_insert,mem_singleton,Prod.mk.injEq]
      omega
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp hn]

end DigitCuts
end


noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

/-- The number of potentially independent cuts is sharp. There are s internal cuts
in a product of s+1 Sidon alphabets. The base grows with p. -/
theorem independent_cuts (s p : ℕ) (hprime : p.Prime) (hp : 2 < p) :
    ∃ A : Finset ℕ, A.card = p^(s+1) ∧ InRange A ((4*p^2)^(s+1)) ∧
      (∀ n, (unordered A n).card ≤ 2^s) ∧
      ∀ i, 1 ≤ i → i ≤ s → info A ((4*p^2)^i) 0 = 0 := by
  let : Fact p.Prime := ⟨hprime⟩
  have hp' : 0 < p := by omega
  have hx : InRange (alphabet p) (4*p^2) := by
    intro a ha
    have h := alphabet_range hp' a ha
    omega
  let A := words (4*p^2) (alphabet p) (s+1)
  refine ⟨A,?_,words_range hx _,?_,fun i _ hi => words_info hx (by omega)⟩
  · unfold A
    rw [words_size hx,alphabet_size hp']
  · intro n
    have h1 := switch A n
    have h2 : (pairs A n).card ≤ 2^(s+1) :=
      words_cap (alphabet_sum hp') (alphabet_cap hp) (s+1) n
    rw [pow_succ] at h2
    omega

theorem arbitrarily_large_products (s X : ℕ) :
    ∃ p ≥ X, ∃ A : Finset ℕ, A.card = p^(s+1) ∧ InRange A ((4*p^2)^(s+1)) ∧
      (∀ n, (unordered A n).card ≤ 2^s) ∧
      ∀ i, 1 ≤ i → i ≤ s → info A ((4*p^2)^i) 0 = 0 := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (X+3)
  exact ⟨p,by omega,independent_cuts s p hprime (by omega)⟩

end DigitCuts
end

/-! # VII. Necessary conditions for an asymptotic basis -/

noncomputable section
namespace DigitCuts
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v : ℕ}

variable {q : ℝ} {H I J U : Finset ℕ} {M T : ℕ → ℕ}
variable {S : ℕ → Finset ℕ}

/-- The first n nonnegative integers, intersected with P. -/
def initial (P : Set ℕ) (n : ℕ) := (range n).filter fun a => a ∈ P

lemma mem_initial {P : Set ℕ} : a ∈ initial P n ↔ a < n ∧ a ∈ P := by
  simp [initial]

lemma initial_range (P : Set ℕ) (n : ℕ) : InRange (initial P n) n :=
  fun _ ha => (mem_initial.mp ha).1

def rep (P : Set ℕ) (x : ℕ) := (unordered (initial P (x+1)) x).card

lemma initial_cap (P : Set ℕ) (n r : ℕ) :
    (unordered (initial P n) r).card ≤ rep P r := by
  apply card_le_card
  rintro ⟨a,b⟩ hab
  obtain ⟨h,h'⟩ := mem_filter.mp hab
  obtain ⟨ha,hb,he⟩ := mem_pairs.mp h
  exact mem_filter.mpr ⟨mem_pairs.mpr ⟨mem_initial.mpr ⟨by omega,(mem_initial.mp ha).2⟩,
    mem_initial.mpr ⟨by omega,(mem_initial.mp hb).2⟩,he⟩,h'⟩

lemma dense_initial {P : Set ℕ} (hh : ∀ r ≥ k, ∃ a ∈ P, ∃ b ∈ P, a+b=r)
    (hn : 2*k < n) : √(n:ℝ) ≤ 2*((initial P n).card:ℝ) := by
  let E := initial P n
  have hc : (range (n-k)).image (fun a => a+k) ⊆
      (E ×ˢ E).image (fun z => z.1 + z.2) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    have := mem_range.mp hx
    obtain ⟨a,ha,b,hb,he⟩ := hh (x+k) (by omega)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_initial.mpr ⟨by omega,ha⟩,mem_initial.mpr ⟨by omega,hb⟩⟩,he⟩
  have hs := (card_le_card hc).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e),
    card_range,card_product] at hs
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by
    rw [mul_pow]
    exact_mod_cast (show n ≤ 2^2 * E.card^2 by rw [sq E.card]; omega)⟩

/-- A simultaneous restriction on every sufficiently long initial segment of any
putative asymptotic basis with eventually bounded unordered representations. -/
theorem basis_restriction (P : Set ℕ) (k r : ℕ)
    (hc : ∀ x ≥ k, ∃ a ∈ P, ∃ b ∈ P, a+b=x)
    (hb : ∀ x ≥ k, rep P x ≤ r) :
    ∃ s : ℕ, 0 < s ∧ ∀ n : ℕ, 2*k < n → ∀ M T : ℕ → ℕ, ∀ q : ℝ,
      Spaced M s q → 1 ≤ q → q * √(M s:ℝ) ≤ √(n:ℝ) →
      Real.log q - Real.log (2*((s:ℝ)+1)) - s * Real.log (8 * 2^(s+1)) ≤
        ∑ i ∈ range s, info (initial P n) (M (i+1)) (T i) := by
  let s := r+(k+1)^2+1
  have hs : 0 < s := by unfold s; omega
  have hpr (x : ℕ) : rep P x < 2^s := by
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := s))
    by_cases hx : k ≤ x
    · exact (hb x hx).trans (by unfold s; omega)
    have hj : (initial P (x+1)).card ≤ k+1 :=
      (card_filter_le ..).trans (by rw [card_range]; omega)
    have he : rep P x ≤ (initial P (x+1)).card * (initial P (x+1)).card := by
      rw [← card_product]
      exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
    exact (he.trans (Nat.mul_le_mul hj hj)).trans (by unfold s; rw [sq]; omega)
  refine ⟨s,hs,fun n hn M T q hsp hq ht => ?_⟩
  have h0 : 0 < n := by omega
  have hp := dense_initial hc hn
  have hk : 0 < ((initial P n).card:ℝ) := by
    have : 0 < √(n:ℝ) := by positivity
    linarith
  have hh := green_structure (fun x => (initial_cap P n x).trans_lt (hpr x))
    (initial_range P n) h0 (card_pos.mp (Nat.cast_pos.mp hk)) hsp hq ht T
  apply le_trans _ hh
  apply sub_le_sub
  · apply sub_le_sub_left
    refine Real.log_le_log (by positivity) ((div_le_iff₀ hk).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (s:ℝ)+1 by positivity)]
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine Real.log_le_log (by positivity) ((div_le_iff₀ hk).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (2:ℝ)^(s+1) by positivity)]

end DigitCuts
end

theorem solution :
    ∀ (s n : ℕ) (A : Finset ℕ) (M T : ℕ → ℕ) (q : ℝ),
    (∀ r : ℕ, (((A.product A).filter (fun z => z.1 + z.2 = r)).filter
      (fun z => z.1 ≤ z.2)).card < 2^s) →
    (∀ a ∈ A, a < n) → 0 < n → A.Nonempty →
    (M 0 = 1 ∧ ∀ i < s, 0 < M (i+1) ∧
      q^(2^(s-i) : ℕ) * Real.sqrt (M i : ℝ) ≤ Real.sqrt (M (i+1) : ℝ)) →
    1 ≤ q → q * Real.sqrt (M s : ℝ) ≤ Real.sqrt (n : ℝ) →
    Real.log q - Real.log (((s:ℝ)+1) * Real.sqrt (n:ℝ) / A.card) -
      (s:ℝ) * Real.log (4 * 2^(s+1) * Real.sqrt (n:ℝ) / A.card) ≤
      ∑ i ∈ Finset.range s, (∑ a ∈ A,
        Real.log ((A.card:ℝ) / (
          ((A.filter (fun b => (b + T i) / M (i+1) = (a + T i) / M (i+1))).card:ℝ) *
          ((A.filter (fun b => (b + T i) % M (i+1) = (a + T i) % M (i+1))).card:ℝ)))) /
          (A.card:ℝ) := by
  intro s n A M T q h ha hn hk hs hq ht
  exact DigitCuts.green_structure (s := s) (A := A) (M := M) (q := q) h ha hn hk hs hq ht T
