-- Prove2me | solution 1 for Renneson.Research.Modulus.SignedRows.Fixed.balanced_large
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:24:14.056206+00:00
-- url     : https://prove2.me/submissions/4431cbf7-58b0-41d8-904f-f8ee0c6aca67

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference
import Theorems.hex_b3.hex_c4.Thm_Renneson_Research_Modulus_SignedRows_bollobas
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- FormalRows.Uniform
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

open scoped Classical in
def ind (p : Prop) : ℚ := if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p <;> simp [hp]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg q

section Mean
variable {Ω ι : Type*} [Fintype Ω]

def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω

def prob (E : Ω → Prop) : ℚ := mean (fun ω => ind (E ω))

theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (by positivity)

@[simp] theorem mean_const [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ q hc]

theorem mean_sum (s : Finset ι) (f : ι → Ω → ℚ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : Ω → ℚ) :
    mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_mul (q : ℚ) (f : Ω → ℚ) :
    mean (fun ω => q * f ω) = q * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by rw [show E = F from funext (fun ω => propext (h ω))]

theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := mean_mono (fun ω => ind_mono (h ω))

theorem prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob mean
  exact div_nonneg (sum_nonneg (fun _ _ => ind_nonneg _)) (by positivity)

@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob]

theorem prob_le_sum {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω → ∃ i ∈ s, F i ω) : prob E ≤ ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  apply mean_mono
  intro ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := h ω hω
    exact (ind_mono (fun _ => hF)).trans (single_le_sum (f := fun j => ind (F j ω))
      (fun _ _ => ind_nonneg _) hi)
  · rw [ind_false hω]
    exact sum_nonneg (fun _ _ => ind_nonneg _)

theorem prob_partition {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω ↔ ∃ i ∈ s, F i ω)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    prob E = ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  congr 1
  funext ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := (h ω).mp hω
    rw [sum_eq_single_of_mem i hi, ind_true hω, ind_true hF]
    intro j hj hji
    exact ind_false (fun hFj => hji (unique ω j hj i hi hFj hF))
  · rw [ind_false hω]
    exact (sum_eq_zero (fun i hi => ind_false (fun hFi => hω ((h ω).mpr ⟨i,hi,hFi⟩)))).symm

end Mean

variable {α : Type*} [Fintype α] [DecidableEq α]

def flipAt (x y : α) (σ : Ranking α) : Ranking α := (Equiv.swap x y).trans σ

@[simp] theorem flipAt_apply (x y z : α) (σ : Ranking α) :
    flipAt x y σ z = σ (Equiv.swap x y z) := rfl

@[simp] theorem flipAt_twice (x y : α) (σ : Ranking α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp

theorem prob_flip (x y : α) (E : Ranking α → Prop) :
    prob (fun σ => E (flipAt x y σ)) = prob E := by
  let e : Equiv.Perm (Ranking α) :=
    ⟨flipAt x y, flipAt x y, flipAt_twice x y, flipAt_twice x y⟩
  unfold prob mean
  exact congrArg (fun q : ℚ => q / Fintype.card (Ranking α))
    (Equiv.sum_comp e (fun σ => ind (E σ)))

omit [Fintype α] in
theorem swap_mem {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) {z : α}
    (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h] using hy
  by_cases k : z = y
  · simpa [k] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h k]

def Stable (S : Finset α) (E : Ranking α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, E (flipAt x y σ) ↔ E σ

theorem Stable.mono {S T : Finset α} {E : Ranking α → Prop}
    (h : Stable S E) (ht : T ⊆ S) : Stable T E :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem Stable.and {S : Finset α} {E F : Ranking α → Prop}
    (he : Stable S E) (hf : Stable S F) : Stable S (fun σ => E σ ∧ F σ) :=
  fun x hx y hy σ => and_congr (he x hx y hy σ) (hf x hx y hy σ)

/-- With `first = true` select the first label, otherwise select the last. -/
def Extreme (first : Bool) (σ : Ranking α) (S : Finset α) (x : α) : Prop :=
  ∀ y ∈ S, if first then σ x ≤ σ y else σ y ≤ σ x

omit [DecidableEq α] in
theorem extreme_exists (first : Bool) (σ : Ranking α) (S : Finset α) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme first σ S x := by
  cases first
  · simpa [Extreme] using S.exists_max_image (fun x => σ x) hne
  · simpa [Extreme] using S.exists_min_image (fun x => σ x) hne

omit [DecidableEq α] in
theorem extreme_unique {first : Bool} {σ : Ranking α} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ex : Extreme first σ S x) (ey : Extreme first σ S y) :
    x = y := by
  have h := ex y hy
  have k := ey x hx
  apply σ.injective
  cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
  · exact le_antisymm k h
  · exact le_antisymm h k

theorem extreme_flip {first : Bool} {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S)
    (σ : Ranking α) :
    Extreme first (flipAt x y σ) S z ↔ Extreme first σ S (Equiv.swap x y z) := by
  constructor
  · intro h t ht
    simpa only [flipAt_apply, Equiv.swap_apply_self] using h _ (swap_mem hx hy ht)
  · intro h t ht
    exact h _ (swap_mem hx hy ht)

theorem extreme_stable {x : α} {S T : Finset α} (hT : T ⊆ S) (hx : x ∉ T)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  change Extreme first (flipAt y z σ) S x ↔ Extreme first σ S x
  rw [extreme_flip (hT hy) (hT hz), Equiv.swap_apply_of_ne_of_ne hxy hxz]

theorem extreme_stable_off {x : α} {S T : Finset α} (hx : x ∈ S) (hd : Disjoint T S)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have fixed (u : α) (hu : u ∈ S) : flipAt y z σ u = σ u := by
    have ne (v : α) (hv : v ∈ T) : u ≠ v :=
      fun h => disjoint_left.mp hd hv (h ▸ hu)
    rw [flipAt_apply, Equiv.swap_apply_of_ne_of_ne (ne y hy) (ne z hz)]
  unfold Extreme
  exact forall_congr' (fun u => forall_congr' (fun hu => by rw [fixed x hx, fixed u hu]))

theorem prob_extreme {S : Finset α} {x : α} {E : Ranking α → Prop}
    (he : Stable S E) (first : Bool) (hx : x ∈ S) :
    (S.card : ℚ) * prob (fun σ => E σ ∧ Extreme first σ S x) = prob E := by
  let F (u : α) (σ : Ranking α) := E σ ∧ Extreme first σ S u
  have same (y : α) (hy : y ∈ S) : prob (F y) = prob (F x) := by
    rw [← prob_flip x y (F y)]
    apply prob_congr
    intro σ
    unfold F
    rw [he x hx y hy, extreme_flip hx hy, Equiv.swap_apply_right]
  have partition := prob_partition (E := E) S F (by
    intro σ
    constructor
    · intro h
      obtain ⟨u,hu,hu'⟩ := extreme_exists first σ S ⟨x,hx⟩
      exact ⟨u,hu,h,hu'⟩
    · rintro ⟨u,_,h,_⟩
      exact h) (fun _ _ hi _ hj hf hg => extreme_unique hi hj hf.2 hg.2)
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at partition
  exact partition.symm

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Permutation
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)

theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)

theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)

theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp

variable {α ι : Type*}

theorem Crossing.mono {s t : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (ht : t ⊆ s) : Crossing t P Q :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Crossing.strip [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (U : Finset α)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ Q j → x ∉ U) :
    Crossing s (fun i => P i \ U) (fun i => Q i \ U) := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h i hi j hj hne
  have no := hu i hi j hj x hx hy
  exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,mem_sdiff.mpr ⟨hy,no⟩⟩

variable [Fintype α]

def Sep (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, σ x < σ y

theorem Sep.mono {σ : Ranking α} {P Q P' Q' : Finset α}
    (h : Sep σ P Q) (hl : P' ⊆ P) (hr : Q' ⊆ Q) : Sep σ P' Q' :=
  fun x hx y hy => h x (hl hx) y (hr hy)

theorem Crossing.unique_sep {s : Finset ι} {P Q : ι → Finset α} (h : Crossing s P Q)
    (σ : Ranking α) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
    (h1 : Sep σ (P i) (Q i)) (h2 : Sep σ (P j) (Q j)) : i = j := by
  by_contra ne
  obtain ⟨x,hx,hy⟩ := h i hi j hj ne
  obtain ⟨y,hz,hw⟩ := h j hj i hi (Ne.symm ne)
  exact lt_asymm (h1 x hx y hw) (h2 y hz x hy)

variable [DecidableEq α]

theorem sep_stable {S P Q : Finset α} (hp : S ⊆ P ∨ Disjoint S P)
    (hq : S ⊆ Q ∨ Disjoint S Q) : Stable S (fun σ => Sep σ P Q) := by
  intro x hx y hy σ
  have good (A : Finset α) (ha : S ⊆ A ∨ Disjoint S A) {z : α} (hz : z ∈ A) :
      Equiv.swap x y z ∈ A := by
    rcases ha with h | h
    · exact swap_mem (h hx) (h hy) hz
    · have hne (u : α) (hu : u ∈ S) : z ≠ u :=
        fun e => disjoint_left.mp h hu (e ▸ hz)
      rwa [Equiv.swap_apply_of_ne_of_ne (hne _ hx) (hne _ hy)]
  have step (τ : Ranking α) (h : Sep τ P Q) : Sep (flipAt x y τ) P Q :=
    fun a ha b hb => h _ (good _ hp ha) _ (good _ hq hb)
  exact ⟨fun h => by simpa only [flipAt_twice] using step _ h, step σ⟩

private theorem sep_first_iff {σ : Ranking α} {P Q : Finset α} (hd : Disjoint P Q)
    (hne : P.Nonempty) :
    Sep σ P Q ↔ ∃ x ∈ P, Extreme true σ (P ∪ Q) x ∧ Sep σ (P.erase x) Q := by
  constructor
  · intro h
    obtain ⟨x,hx,hmin⟩ := P.exists_min_image (fun x => σ x) hne
    refine ⟨x,hx,?_,h.mono (erase_subset _ _) (Subset.refl _)⟩
    intro y hy
    simp only [if_true]
    rcases mem_union.mp hy with hy | hy
    · exact hmin y hy
    · exact (h x hx y hy).le
  · rintro ⟨x,hx,e,h⟩ a ha b hb
    by_cases hax : a = x
    · subst a
      have le : σ x ≤ σ b := e b (mem_union_right _ hb)
      exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ hb))
    · exact h a (mem_erase.mpr ⟨hax,ha⟩) b hb

private theorem choose_step {p : ℕ} (h : p ≠ 0) (q : ℕ) :
    (p : ℚ) * (p+q).choose p =
    ((p+q : ℕ) : ℚ) * (p-1+q).choose (p-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  norm_cast
  rw [Nat.succ_sub_one, Nat.succ_add, mul_comm, ← Nat.add_one_mul_choose_eq]

theorem prob_sep_mul_of_stable (P Q : Finset α) (E : Ranking α → Prop)
    (hd : Disjoint P Q) (hE : Stable (P ∪ Q) E) :
    ((P.card+Q.card).choose P.card : ℚ) * prob (fun σ => E σ ∧ Sep σ P Q) = prob E := by
  induction P using Finset.strongInductionOn generalizing E with
  | _ P ih =>
    by_cases hn : P = ∅
    · simp [hn, Sep]
    have hne := nonempty_iff_ne_empty.mpr hn
    have hc := card_pos.mpr hne
    let U := P ∪ Q
    let B (x : α) (σ : Ranking α) := E σ ∧ Extreme true σ U x
    let F (x : α) (σ : Ranking α) := B x σ ∧ Sep σ (P.erase x) Q
    have partition :
        prob (fun σ => E σ ∧ Sep σ P Q) = ∑ x ∈ P, prob (F x) := by
      apply prob_partition
      · intro σ
        rw [sep_first_iff hd hne]
        constructor
        · rintro ⟨e,x,hx,a,b⟩
          exact ⟨x,hx,⟨e,a⟩,b⟩
        · rintro ⟨x,hx,⟨e,a⟩,b⟩
          exact ⟨e,x,hx,a,b⟩
      · intro σ x hx y hy a b
        exact extreme_unique (mem_union_left _ hx) (mem_union_left _ hy) a.1.2 b.1.2
    have count (x : α) (hx : x ∈ P) :
        ((P.card+Q.card : ℕ) : ℚ) * (((P.card-1+Q.card).choose (P.card-1) : ℚ) *
          prob (F x)) = prob E := by
      have sub : P.erase x ∪ Q ⊆ U := union_subset_union (erase_subset _ _) (Subset.refl _)
      have off : x ∉ P.erase x ∪ Q := by simp [disjoint_left.mp hd hx]
      have stable : Stable (P.erase x ∪ Q) (B x) :=
        (hE.mono sub).and (extreme_stable sub off true)
      have h := ih (P.erase x) (erase_ssubset hx) (B x)
        (hd.mono_left (erase_subset _ _)) stable
      rw [card_erase_of_mem hx] at h
      unfold F
      rw [h, ← card_union_of_disjoint hd]
      exact prob_extreme hE true (mem_union_left _ hx)
    apply mul_left_cancel₀ (show (P.card : ℚ) ≠ 0 by positivity)
    rw [partition, ← mul_assoc, choose_step hc.ne', mul_assoc, mul_sum]
    simp_rw [mul_sum]
    rw [sum_congr rfl count, sum_const, nsmul_eq_mul]

theorem prob_sep (P Q : Finset α) (hd : Disjoint P Q) :
    prob (fun σ => Sep σ P Q) = cost P.card Q.card := by
  have h := prob_sep_mul_of_stable P Q (fun _ => True) hd (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and, prob_true] at h
  exact (eq_div_iff (choose_pos _ _).ne').mpr ((mul_comm _ _).trans h)

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Ratios
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (base : (k.choose (k / 2) : ℚ) ≤ c * 2^k)
    {p q : ℕ} (size : k ≤ p + q) : ratio p q ≤ c := by
  have bound (n : ℕ) (hn : k ≤ n) : ∀ i : ℕ, (n.choose i : ℚ) ≤ c * 2^n := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro i
      exact (show (k.choose i : ℚ) ≤ k.choose (k/2) by
        exact_mod_cast Nat.choose_le_middle i k).trans base
    | succ n _ ih =>
      intro i
      rw [pow_succ]
      have h : 0 ≤ c * 2^n := by positivity
      cases i with
      | zero =>
        have hz := ih 0
        simp only [Nat.choose_zero_right, Nat.cast_one] at hz ⊢
        linarith
      | succ i =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        linarith [ih i, ih (i+1)]
  exact (div_le_iff₀ (by positivity : 0 < (2:ℚ)^(p+q))).mpr (bound _ size p)

theorem ratio_ten {p q : ℕ} (h : 10 ≤ p+q) : ratio p q ≤ 63/256 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

/-- Ratio of an interleaved separation cost to the two unconditioned costs. -/
def interleave (p q i j : ℕ) : ℚ :=
  (((p+q).choose p : ℚ) * (i+j).choose i) / ((p+i+(q+j)).choose (p+i) : ℚ)

theorem interleave_cost (p q i j : ℕ) :
    cost (p+i) (q+j) = interleave p q i j * cost p q * cost i j := by
  have hp := (choose_pos p q).ne'
  have hi := (choose_pos i j).ne'
  have ha := (choose_pos (p+i) (q+j)).ne'
  unfold cost interleave
  field_simp

theorem interleave_bound {p q : ℕ} {c : ℚ}
    (hc : 0 ≤ c) (a : interleave p q 1 0 ≤ c) (b : interleave p q 0 1 ≤ c)
    {i j : ℕ} (h : 1 ≤ i+j) : interleave p q i j ≤ c := by
  have criterion (u v : ℕ) : interleave p q u v ≤ c ↔
      ((p+q).choose p : ℚ) * (u+v).choose u ≤ c * (p+u+(q+v)).choose (p+u) :=
    div_le_iff₀ (choose_pos (p+u) (q+v))
  rw [criterion] at a b ⊢
  induction i generalizing j with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero] at b ⊢
    exact b.trans (mul_le_mul_of_nonneg_left (by
      exact_mod_cast Nat.choose_le_choose p (show p+(q+1) ≤ p+(q+j) by omega)) hc)
  | succ i ih =>
    induction j with
    | zero =>
      simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one] at a ⊢
      rw [Nat.choose_symm_add (a:=p+1) (b:=q)] at a
      rw [Nat.choose_symm_add (a:=p+i.succ) (b:=q)]
      exact a.trans (mul_le_mul_of_nonneg_left (by
        exact_mod_cast Nat.choose_le_choose q (show p+1+q ≤ p+i.succ+q by omega)) hc)
    | succ j ihj =>
      have x := ih (j:=j+1) (by omega)
      have y := ihj (by omega)
      rw [show i.succ+j.succ = (i+j.succ).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add,
          show p+i.succ+(q+j.succ) = (p+i+(q+j.succ)).succ by omega,
          show p+i.succ = (p+i).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add]
      rw [show i.succ+j = i+j.succ by omega,
          show p+i.succ+(q+j) = p+i+(q+j.succ) by omega] at y
      exact add_le_add x y

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Inversion
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def block (P : Finset α) (x y : α) : Finset α := insert y (P.erase x)

variable {P Q L R : Finset α} {x y : α}

theorem mem_block_iff {a : α} : a ∈ block P x y ↔ a = y ∨ a ≠ x ∧ a ∈ P := by
  simp [block]

@[simp] theorem mem_block (P : Finset α) (x y : α) : y ∈ block P x y :=
  mem_insert_self _ _

theorem block_subset (P : Finset α) {Q : Finset α} (hy : y ∈ Q) (x : α) :
    block P x y ⊆ P ∪ Q := by
  intro u hu
  rcases mem_block_iff.mp hu with rfl | ⟨_,h⟩
  · exact mem_union_right _ hy
  · exact mem_union_left _ h

theorem block_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    (block P x y).card = P.card := by
  have hn := disjoint_right.mp hd hy
  have hp := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  rw [block, card_insert_of_notMem (by simp [hn]), card_erase_of_mem hx]
  omega

theorem block_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    Disjoint (block P x y) (block Q y x) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_block_iff.mp ha with rfl | ⟨hne,hp⟩ <;>
    rcases mem_block_iff.mp hb with e | ⟨hne',hq⟩
  · exact disjoint_left.mp hd hx (e ▸ hy)
  · exact hne' rfl
  · exact hne e
  · exact disjoint_left.mp hd hp hq

variable [Fintype α] {σ : Ranking α}

/-- Probability of the last point in one set and the first point in a disjoint set. -/
theorem prob_extremes {E : Ranking α → Prop} (hp : Stable P E) (hq : Stable Q E)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => (E σ ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      prob E / ((P.card : ℚ)*Q.card) := by
  have cp : (0:ℚ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  have cq : (0:ℚ) < Q.card := by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨y,hy⟩)
  have one := prob_extreme hp false hx
  have two := prob_extreme (hq.and (extreme_stable_off hx hd.symm false)) true hy
  apply (eq_div_iff (mul_pos cp cq).ne').mpr
  rw [mul_comm, mul_assoc, two, one]

/-- An image with positive endpoint x and negative endpoint y. -/
def Image (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop :=
  (Sep σ (block P x y) (block Q y x) ∧ Extreme false σ (block P x y) y) ∧
    Extreme true σ (block Q y x) x

theorem Image.mid (h : Image σ P Q x y) : σ y < σ x :=
  h.1.1 _ (mem_block _ _ _) _ (mem_block _ _ _)

theorem Image.left (h : Image σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x)
    (hd : Disjoint P Q) (hy : y ∈ Q) : σ a < σ y := by
  have le : σ a ≤ σ y := h.1.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd ha ((σ.injective eq).symm ▸ hy))

theorem Image.right (h : Image σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y)
    (hd : Disjoint P Q) (hx : x ∈ P) : σ x < σ a := by
  have le : σ x ≤ σ a := h.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ ha))

theorem prob_image (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => Image σ P Q x y) = cost P.card Q.card / ((P.card : ℚ)*Q.card) := by
  have hb := block_disjoint hd hx hy
  unfold Image
  rw [prob_extremes (sep_stable (Or.inl (Subset.refl _)) (Or.inr hb))
    (sep_stable (Or.inr hb.symm) (Or.inl (Subset.refl _))) hb (mem_block _ _ _) (mem_block _ _ _),
    prob_sep _ _ hb, block_card hd hx hy, block_card hd.symm hy hx]

theorem Image.pins {x' y' : α} (h : Image σ P Q x y)
    (h' : Image σ P Q x' y') (hx : x ∈ P) (hy : y ∈ Q)
    (hx' : x' ∈ P) (hy' : y' ∈ Q) (hd : Disjoint P Q) : x = x' ∧ y = y' := by
  constructor
  · by_contra ne
    exact lt_asymm ((h.left hx' (Ne.symm ne) hd hy).trans h.mid) ((h'.left hx ne hd hy').trans h'.mid)
  · by_contra ne
    exact lt_asymm (h.mid.trans (h.right hy' (Ne.symm ne) hd hx))
      (h'.mid.trans (h'.right hy ne hd hx'))

def Inverted (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Image σ P Q x y

theorem prob_inverted_partition (hd : Disjoint P Q) :
    prob (fun σ => Inverted σ P Q) =
      ∑ x ∈ P, ∑ y ∈ Q, prob (fun σ => Image σ P Q x y) := by
  let E (x : α) (σ : Ranking α) := ∃ y ∈ Q, Image σ P Q x y
  have hp : prob (fun σ => Inverted σ P Q) = ∑ x ∈ P, prob (E x) := by
    apply prob_partition _ _ (fun _ => Iff.rfl)
    rintro σ x hx u hu ⟨y,hy,h⟩ ⟨v,hv,h'⟩
    exact (h.pins h' hx hy hu hv hd).1
  rw [hp]
  apply sum_congr rfl
  intro x hx
  exact prob_partition Q (fun y σ => Image σ P Q x y) (fun _ => Iff.rfl)
    (fun _ _ hy _ hv h h' => (h.pins h' hx hy hx hv hd).2)

theorem prob_inverted (hd : Disjoint P Q) (hp : P.Nonempty) (hq : Q.Nonempty) :
    prob (fun σ => Inverted σ P Q) = cost P.card Q.card := by
  have p := card_pos.mpr hp
  have q := card_pos.mpr hq
  rw [prob_inverted_partition hd]
  calc
    _ = ∑ _x ∈ P, ∑ _y ∈ Q, cost P.card Q.card / ((P.card : ℚ)*Q.card) :=
      sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => prob_image hd hx hy
    _ = _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      field_simp

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Coverage
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]
variable {P Q L R : Finset α} {x y : α}

/-- The two reverse signs are forced. All other overlap agrees with the exchanged blocks. -/
structure Fits (P Q : Finset α) (x y : α) (L R : Finset α) : Prop where
  pinL : y ∈ L
  pinR : x ∈ R
  sideL : ∀ a ∈ L, a ∈ P ∪ Q → a ∈ block P x y
  sideR : ∀ a ∈ R, a ∈ P ∪ Q → a ∈ block Q y x

theorem Fits.internal (h : Fits P Q x y L R)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0) :
    L ⊆ block P x y ∧ R ⊆ block Q y x := by
  obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp e
  constructor
  · intro a ha
    apply h.sideL a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hl] at this
    exact notMem_empty _ this
  · intro a ha
    apply h.sideR a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hr] at this
    exact notMem_empty _ this

theorem Fits.exact_of_size (h : Fits P Q x y L R)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0)
    (hl : P.card ≤ L.card) (hr : Q.card ≤ R.card) :
    L = block P x y ∧ R = block Q y x := by
  exact ⟨eq_of_subset_of_card_le (h.internal e).1 ((block_card hd hx hy).le.trans hl),
    eq_of_subset_of_card_le (h.internal e).2 ((block_card hd.symm hy hx).le.trans hr)⟩

theorem fits_crossing {s : Finset ι} {U V : ι → Finset α}
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hc : Crossing s U V) (hf : ∀ i ∈ s, Fits P Q x y (U i) (V i)) :
    Crossing s (fun i => U i \ (P ∪ Q)) (fun i => V i \ (P ∪ Q)) := by
  apply hc.strip
  intro i hi j hj a ha hb hmem
  exact disjoint_left.mp (block_disjoint hd hx hy)
    ((hf i hi).sideL a ha hmem) ((hf j hj).sideR a hb hmem)

variable [Fintype α] {σ : Ranking α}

structure Gap (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop where
  disj : Disjoint P Q
  pos : x ∈ P
  neg : y ∈ Q
  img : Image σ P Q x y

theorem Gap.left (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x) :
    σ a < σ y := h.img.left ha hne h.disj h.neg

theorem Gap.right (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y) :
    σ x < σ a := h.img.right ha hne h.disj h.pos

theorem Gap.le_last (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) :
    σ a ≤ σ x := by
  by_cases e : a = x
  · rw [e]
  exact ((h.left ha e).trans h.img.mid).le

theorem Gap.first_le (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) :
    σ y ≤ σ a := by
  by_cases e : a = y
  · rw [e]
  exact (h.img.mid.trans (h.right ha e)).le

theorem Gap.outside (h : Gap σ P Q x y) {a : α} (l : σ y < σ a) (r : σ a < σ x) :
    a ∉ P ∪ Q := by
  intro hmem
  rcases mem_union.mp hmem with hp | hq
  · exact lt_asymm l (h.left hp (fun e => r.ne (congrArg σ e)))
  · exact lt_asymm r (h.right hq (fun e => l.ne (congrArg σ e.symm)))

theorem Gap.fits (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sort : ∀ a ∈ L, ∀ b ∈ R, a ∈ Q → b ∈ P → σ a < σ b) :
    Fits P Q x y L R := by
  obtain ⟨i,hi,hq⟩ := lc
  obtain ⟨j,hp,hj⟩ := rc
  have forceL (a : α) (ha : a ∈ L) (ha' : a ∈ Q) : a = y := by
    by_contra ne
    exact lt_asymm (h.right ha' ne) ((sort a ha j hj ha' hp).trans_le (h.le_last hp))
  have forceR (b : α) (hb : b ∈ R) (hb' : b ∈ P) : b = x := by
    by_contra ne
    exact lt_asymm (h.left hb' ne) ((h.first_le hq).trans_lt (sort i hi b hb hq hb'))
  have py : y ∈ L := forceL i hi hq ▸ hi
  have px : x ∈ R := forceR j hj hp ▸ hj
  refine ⟨py,px,?_,?_⟩
  · intro a ha hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inr ⟨fun e => disjoint_left.mp hd ha (e.symm ▸ px),hm⟩
    · exact Or.inl (forceL _ ha hm)
  · intro b hb hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inl (forceR _ hb hm)
    · exact Or.inr ⟨fun e => disjoint_right.mp hd hb (e.symm ▸ py),hm⟩

theorem Gap.fits_sep (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sep : Sep σ L R) : Fits P Q x y L R :=
  h.fits hd lc rc (fun a ha b hb _ _ => sep a ha b hb)

theorem Gap.fits_nested {a b : α} (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (left : σ y < σ b) (right : σ a < σ x) : Fits P Q x y L R := by
  have outsideA := h.outside (left.trans k.img.mid) right
  have outsideB := h.outside left (k.img.mid.trans right)
  apply h.fits k.disj lc rc
  intro u hu v hv uq vp
  have ua : u ≠ a := fun e => outsideA (mem_union_right _ (e ▸ uq))
  have vb : v ≠ b := fun e => outsideB (mem_union_left _ (e ▸ vp))
  exact ((k.left hu ua).trans k.img.mid).trans (k.right hv vb)

theorem Gap.merge (h : Gap σ P Q x y) (hl : y ∈ L) (hr : x ∈ R)
    (sep : Sep σ L R) :
    Sep σ (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  intro a ha b hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact h.img.1.1 a ha b hb
  · exact lt_of_le_of_lt (show σ a ≤ σ y from h.img.1.2 a ha)
      (sep y hl b (mem_sdiff.mp hb).1)
  · exact (sep a (mem_sdiff.mp ha).1 x hr).trans_le (show σ x ≤ σ b from h.img.2 b hb)
  · exact sep a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    Disjoint (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact disjoint_left.mp (block_disjoint hd hx hy) ha hb
  · exact (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  · exact (mem_sdiff.mp ha).2 (by rw [union_comm]; exact block_subset _ hx _ hb)
  · exact disjoint_left.mp he (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) (L : Finset α) :
    (block P x y ∪ (L \ (P ∪ Q))).card = P.card + (L \ (P ∪ Q)).card := by
  have d : Disjoint (block P x y) (L \ (P ∪ Q)) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  rw [card_union_of_disjoint d, block_card hd hx hy]

theorem prob_pinned (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hp : P ⊆ L) (hq : Q ⊆ R) (he : Disjoint L R) :
    prob (fun σ => (Sep σ L R ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      cost L.card R.card / ((P.card : ℚ)*Q.card) := by
  rw [prob_extremes (sep_stable (Or.inl hp) (Or.inr (he.mono_left hp)))
    (sep_stable (Or.inr (he.symm.mono_left hq)) (Or.inl hq)) hd hx hy, prob_sep _ _ he]

theorem prob_image_sep_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (hl : y ∈ L) (hr : x ∈ R) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  have d := merged_disjoint hd hx hy he
  let U := block P x y ∪ (L \ (P ∪ Q))
  let V := block Q y x ∪ (R \ (P ∪ Q))
  have p := prob_pinned (block_disjoint hd hx hy) (mem_block _ _ _) (mem_block _ _ _)
    (show block P x y ⊆ U from subset_union_left)
    (show block Q y x ⊆ V from subset_union_left) d
  calc
    _ ≤ prob (fun σ => (Sep σ U V ∧ Extreme false σ (block P x y) y) ∧
        Extreme true σ (block Q y x) x) := by
      apply prob_mono
      rintro σ ⟨img,sep⟩
      exact ⟨⟨(Gap.mk hd hx hy img).merge hl hr sep,img.1.2⟩,img.2⟩
    _ = _ := by
      rw [p, prob_image hd hx hy, block_card hd hx hy, block_card hd.symm hy hx]
      have v : V.card = Q.card + (R \ (P ∪ Q)).card := by
        simpa [V, union_comm Q P] using merged_card hd.symm hy hx R
      rw [v, show U.card = _ from merged_card hd hx hy L, interleave_cost]
      ring

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Intervals
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

theorem Gap.compare (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (order : σ y ≤ σ b) :
    x = b ∨ σ a < σ x := by
  obtain ⟨t,ht,hr⟩ := cross
  have eq : t = x := by
    by_contra ne
    exact (h.left ht ne).not_ge (order.trans (k.first_le hr))
  subst t
  exact or_iff_not_imp_left.mpr (fun ne => k.right hr ne)

theorem Gap.left_ne (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (rev : ∃ t ∈ L, t ∈ Q) :
    σ y ≠ σ b := by
  intro eq
  have i := h.compare k cross eq.le
  have j := k.compare h rev eq.ge
  rcases i with e | e
  · exact h.img.mid.ne (eq.trans (congrArg σ e.symm))
  rcases j with f | f
  · exact k.img.mid.ne (eq.symm.trans (congrArg σ f.symm))
  exact lt_asymm e f

variable {s : Finset ι} {U V : ι → Finset α}

def Nested (σ : Ranking α) (P Q L R : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, ∃ a ∈ L, ∃ b ∈ R,
    Image σ P Q x y ∧ Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

theorem first_gap (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → ∀ u v, Gap σ (U j) (V j) u v → σ y < σ v ∧ σ u < σ x := by
  classical
  let T := univ.filter (fun v => ∃ j ∈ s, ∃ u, Gap σ (U j) (V j) u v)
  have ex (i : ι) (hi : i ∈ s) : ∃ u v, Gap σ (U i) (V i) u v := by
    obtain ⟨u,hu,v,hv,img⟩ := active i hi
    exact ⟨u,v,hd _ hi,hu,hv,img⟩
  have nonempty : T.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u,v,g⟩ := ex i hi
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,i,hi,u,g⟩⟩
  obtain ⟨y,hy,hmin⟩ := T.exists_min_image (fun v => σ v) nonempty
  obtain ⟨i,hi,x,h⟩ := (mem_filter.mp hy).2
  have earliest (j : ι) (hj : j ∈ s) (ne : j ≠ i) (u v : α)
      (g : Gap σ (U j) (V j) u v) : σ y < σ v :=
    lt_of_le_of_ne (hmin v (mem_filter.mpr ⟨mem_univ _,j,hj,u,g⟩))
      (h.left_ne g (cross i hi j hj ne.symm) (cross j hj i hi ne))
  refine ⟨i,hi,x,y,h,?_⟩
  intro j hj ne u v k
  have hj' := earliest j hj ne u v k
  refine ⟨hj',?_⟩
  rcases h.compare k (cross i hi j hj ne.symm) hj'.le with touch | inside
  · have card : 0 < ((s.erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩), card_erase_of_mem hi]
      omega
    obtain ⟨l,hl⟩ := card_pos.mp card
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨li,hl⟩ := mem_erase.mp hl
    obtain ⟨a,b,t⟩ := ex l hl
    have hl' := earliest l hl li a b t
    have ha : σ a < σ x := by
      rcases h.compare t (cross i hi l hl li.symm) hl'.le with e | r
      · exact False.elim ((t.left_ne k (cross l hl j hj lj) (cross j hj l hl lj.symm))
          (congrArg σ (e.symm.trans touch)))
      · exact r
    subst v
    rcases t.compare k (cross l hl j hj lj) (t.img.mid.trans ha).le with e | r
    · exact False.elim (ha.ne (congrArg σ e))
    · exact False.elim (lt_asymm ha (k.img.mid.trans r))
  · exact inside

theorem first_pins (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → y ∈ U j ∧ x ∈ V j ∧ Nested σ (U i) (V i) (U j) (V j) := by
  obtain ⟨i,hi,x,y,g,strict⟩ := first_gap σ hd cross active size
  refine ⟨i,hi,x,y,g,?_⟩
  intro j hj ne
  obtain ⟨a,ha,b,hb,img⟩ := active j hj
  have t := Gap.mk (hd j hj) ha hb img
  obtain ⟨l,r⟩ := strict j hj ne a b t
  have fit := g.fits_nested t (cross j hj i hi ne) (cross i hi j hj ne.symm) l r
  exact ⟨fit.pinL,fit.pinR,x,g.pos,y,g.neg,a,ha,b,hb,g.img,img,l,r⟩

theorem nested_weight (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (w : ι → ℚ) (bounds : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ s, w i ≤ 2 + (∑ i ∈ s, w i * ∑ j ∈ s, ind (Nested σ (U i) (V i) (U j) (V j))) / 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let f (i j : ι) := ind (Nested σ (U i) (V i) (U j) (V j))
    have nonneg (i j : ι) : 0 ≤ f i j := ind_nonneg _
    by_cases small : s.card ≤ 2
    · apply le_add_of_le_of_nonneg
      · have val := sum_le_sum (s:=s) (fun i hi => (bounds i hi).2)
        rw [sum_const, nsmul_eq_mul, mul_one] at val
        exact val.trans (by exact_mod_cast small)
      · exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (bounds i hi).1
          (sum_nonneg fun j _ => nonneg i j)) (by norm_num)
    obtain ⟨i,hi,x,y,g,pins⟩ := first_pins σ hd cross active (by omega)
    have sub := erase_subset i s
    have rest := ih _ (erase_ssubset hi) (fun j hj => hd j (sub hj))
      (cross.mono sub) (fun j hj => active j (sub hj)) (fun j hj => bounds j (sub hj))
    have inc : (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) ≤
        ∑ j ∈ s.erase i, w j * ∑ k ∈ s, f j k := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun k _ _ => nonneg j k)) (bounds j (sub hj)).1
    have two : 2 ≤ ∑ j ∈ s, f i j := by
      have count : (∑ j ∈ s.erase i, f i j) = (s.erase i).card := by
        have one (j : ι) (hj : j ∈ s.erase i) : f i j = 1 :=
          ind_true (pins j (sub hj) (mem_erase.mp hj).1).2.2
        rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=f i) (fun j _ _ => nonneg i j))
      rw [count, card_erase_of_mem hi]
      exact_mod_cast (show 2 ≤ s.card-1 by omega)
    have credit := mul_le_mul_of_nonneg_left two (bounds i hi).1
    change _ ≤ 2 + (∑ j ∈ s, w j * ∑ k ∈ s, f j k) / 2
    rw [← add_sum_erase s w hi, ← add_sum_erase s (fun j => w j * ∑ k ∈ s, f j k) hi]
    change _ ≤ 2 + (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) / 2 at rest
    linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Charging
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {Ω ι : Type*} [Fintype Ω]

theorem prob_split (E F : Ω → Prop) :
    prob (fun ω => E ω ∧ F ω) + prob (fun ω => E ω ∧ ¬ F ω) = prob E := by
  unfold prob
  rw [← mean_add]
  congr 1
  funext ω
  by_cases h : F ω <;> simp [h]

theorem sum_ind_eq (s : Finset ι) (G : ι → Prop) [DecidablePred G] :
    (∑ i ∈ s, ind (G i)) = ((s.filter G).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : G i <;> simp [h]

end

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {P Q : ι → Finset α}

def Covered (s : Finset ι) (P Q : ι → Finset α) (σ : Ranking α) : Prop :=
  ∃ i ∈ s, Sep σ (P i) (Q i)

def slack (s : Finset ι) (P Q : ι → Finset α) : ℚ :=
  1 - ∑ i ∈ s, cost (P i).card (Q i).card

theorem slack_eq (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    slack s P Q = prob (fun σ => ¬ Covered s P Q σ) := by
  have split := prob_split (fun _ => True) (Covered s P Q)
  simp only [true_and,prob_true] at split
  have eq : prob (Covered s P Q) = ∑ i ∈ s, cost (P i).card (Q i).card := by
    rw [prob_partition (E:=Covered s P Q) s (fun i σ => Sep σ (P i) (Q i)) (fun _ => Iff.rfl) hc.unique_sep]
    exact sum_congr rfl fun i hi => prob_sep _ _ (hd i hi)
  unfold slack
  rw [← eq, ← split]
  ring

theorem image_inverted_split {L R : Finset α} (d : Disjoint L R)
    (E : Ranking α → Prop) :
    prob (fun σ => Inverted σ L R ∧ E σ) =
      ∑ x ∈ L, ∑ y ∈ R, prob (fun σ => Image σ L R x y ∧ E σ) := by
  let F (x : α) (σ : Ranking α) := ∃ y ∈ R, Image σ L R x y ∧ E σ
  have left : prob (fun σ => Inverted σ L R ∧ E σ) = ∑ x ∈ L, prob (F x) := by
    apply prob_partition
    · intro σ
      constructor
      · rintro ⟨⟨x,hx,y,hy,h⟩,u⟩
        exact ⟨x,hx,y,hy,h,u⟩
      · rintro ⟨x,hx,y,hy,h,u⟩
        exact ⟨⟨x,hx,y,hy,h⟩,u⟩
    · rintro σ x hx u hu ⟨y,hy,h,_⟩ ⟨v,hv,h',_⟩
      exact (h.pins h' hx hy hu hv d).1
  rw [left]
  apply sum_congr rfl
  intro x hx
  exact prob_partition R (fun y σ => Image σ L R x y ∧ E σ) (fun _ => Iff.rfl)
    (fun _ _ hy _ hv h h' => (h.1.pins h'.1 hx hy hx hv d).2)

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Fixed
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Rows.mono (h : Rows A s P Q) (ht : t ⊆ s) : Rows A t P Q where
  pos i hi := h.pos i (ht hi)
  neg i hi := h.neg i (ht hi)
  disj i hi := h.disj i (ht hi)
  inj i hi j hj := h.inj i (ht hi) j (ht hj)

theorem Fixed.mono (h : Fixed A s P Q z) (ht : t ⊆ s) : Fixed A t P Q z where
  toRows := h.toRows.mono ht
  shift i hi := h.shift i (ht hi)

theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm

theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (size : L.card + T.card = S.card + R.card)
    (shift : disp L R = disp S T)
    (distinct : L = S → R = T → False) : ∃ x ∈ L, x ∈ T := by
  apply not_disjoint_iff.mp
  intro ht
  have sub : L.val + T.val ≤ A.val := by
    change (L.disjUnion T ht).val ≤ A.val
    apply val_le_iff.mpr
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hL k) (fun k => hT k)
  have incl : ∀ x ∈ S.val + R.val, x ∈ A := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun k => hS k) (fun k => hR k)
  have eq : S.val + R.val = L.val + T.val := by
    apply subword_eq_of_valid hv sub incl
    · rw [Multiset.card_add, Multiset.card_add]
      exact size.symm
    · rw [Multiset.sum_add, Multiset.sum_add]
      exact (sub_eq_sub_iff_add_eq_add.mp shift).symm
  have ls : L = S := by
    ext x
    constructor
    · intro hx
      have hy : x ∈ S.val + R.val := eq.symm ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp hd hx)
    · intro hx
      have hy : x ∈ L.val + T.val := eq ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp he hx)
  rw [ls] at eq
  exact distinct ls (val_inj.mp (add_left_cancel eq))

theorem Fixed.crossing (h : Fixed A s P Q z) (hv : Valid A)
    (gain : ∀ i ∈ s, ∀ j ∈ s, (P i).card + (Q j).card = (P j).card + (Q i).card) :
    Crossing s P Q := by
  intro i hi j hj hne
  exact cross_of_disp hv (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (gain i hi j hj)
    ((h.shift i hi).trans (h.shift j hj).symm) (fun p q => hne (h.inj i hi j hj p q))

theorem Fixed.crossing_of_gain (h : Fixed A s P Q z) (hv : Valid A)
    {k : ℕ} (gain : ∀ i ∈ s, (P i).card = (Q i).card + k) :
    Crossing s P Q :=
  h.crossing hv (fun i hi j hj => by rw [gain i hi, gain j hj]; omega)

theorem Fixed.crossing_of_balanced (h : Fixed A s P Q z) (hv : Valid A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Crossing s P Q :=
  h.crossing_of_gain hv (k := 0) bal

theorem Board.singleton_unique (h : Board A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (l : L.card = 1) (r : R.card = 1) (a : S.card = 1) (b : T.card = 1)
    (eq : disp L R = disp S T) : L = S ∧ R = T := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp l
  obtain ⟨y,rfl⟩ := card_eq_one.mp r
  obtain ⟨u,rfl⟩ := card_eq_one.mp a
  obtain ⟨v,rfl⟩ := card_eq_one.mp b
  simp only [singleton_subset_iff] at hL hR hS hT
  simp [disp] at eq
  obtain ⟨rfl,rfl⟩ := h.difference hL hR hS hT (by simpa using hd) (by simpa using he) eq
  exact ⟨rfl,rfl⟩

theorem Fixed.singleton_bound (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 1) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (hp i hi) (hq i hi) (hp j hj) (hq j hj)
    ((h.shift i hi).trans (h.shift j hj).symm)
  exact h.inj i hi j hj eq.1 eq.2

theorem disp_strip {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L R X Y : Finset G} (hl : X ⊆ L) (hr : Y ⊆ R) :
    disp (L \ X) (R \ Y) = disp L R - disp X Y := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f := fun x => x) hl, ← sum_sdiff (f := fun x => x) hr]
  abel

theorem Fixed.strip (h : Fixed A s P Q z) {X Y : Finset (ZMod N)}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Fixed A s (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi), ← sdiff_union_of_subset (hx j hj), p])
    (by rw [← sdiff_union_of_subset (hy i hi), ← sdiff_union_of_subset (hy j hj), q])
  shift i hi := by
    rw [disp_strip (hx i hi) (hy i hi), h.shift i hi]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Nested
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

/-- After swapping the inner endpoints the two inner extrema are exterior.
The prescribed outer endpoints remain extrema of their original blocks. -/
def FourPins (σ : Ranking α) (P Q L R : Finset α) (x y a b : α) : Prop :=
  (((Sep σ L R ∧ Extreme false σ L a) ∧ Extreme true σ R b) ∧
     Extreme false σ P x) ∧ Extreme true σ Q y

theorem prob_four_pins (hd : Disjoint L R)
    (hp : P ⊆ L) (hq : Q ⊆ R) (hx : x ∈ P) (hy : y ∈ Q)
    (ha : a ∈ L) (hb : b ∈ R) (na : a ∉ P) (nb : b ∉ Q) :
    prob (fun σ => FourPins σ P Q L R x y a b) =
      cost L.card R.card / ((L.card:ℚ)*R.card) / ((P.card:ℚ)*Q.card) := by
  have p := ((sep_stable (Or.inl hp) (Or.inr (hd.mono_left hp))).and
    (extreme_stable hp na false)).and (extreme_stable_off hb (hd.mono_left hp) true)
  have q := ((sep_stable (Or.inr (hd.symm.mono_left hq)) (Or.inl hq)).and
    (extreme_stable_off ha (hd.symm.mono_left hq) false)).and (extreme_stable hq nb true)
  unfold FourPins
  rw [prob_extremes p q (hd.mono hp hq) hx hy,prob_pinned hd ha hb (Subset.refl _) (Subset.refl _) hd]

theorem Gap.nested_swap (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (left : σ y < σ b) (right : σ a < σ x) :
    FourPins (flipAt a b σ) (block P x y) (block Q y x)
      (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) y x a b := by
  have na := h.outside (left.trans k.img.mid) right
  have nb := h.outside left (k.img.mid.trans right)
  have off (u : α) (hu : u ∈ P ∪ Q) : flipAt a b σ u = σ u := by
    have ua : u ≠ a := fun e => na (e ▸ hu)
    have ub : u ≠ b := fun e => nb (e ▸ hu)
    rw [flipAt_apply,Equiv.swap_apply_of_ne_of_ne ua ub]
  have sub : block Q y x ⊆ P ∪ Q := by rw [union_comm]; exact block_subset _ h.pos _
  have ea : Extreme false (flipAt a b σ) (block P x y ∪ (L \ (P ∪ Q))) a := by
    intro u hu
    change flipAt a b σ u ≤ flipAt a b σ a
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (block_subset _ h.neg _ hm),flipAt_apply,Equiv.swap_apply_left]
      exact ((show σ u ≤ σ y from h.img.1.2 u hm).trans_lt left).le
    · have hl := (mem_sdiff.mp hm).1
      by_cases ua : u = a
      · rw [ua]
      have ub : u ≠ b := fun e => disjoint_left.mp k.disj hl (e.symm ▸ k.neg)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.left hl ua).le
  have eb : Extreme true (flipAt a b σ) (block Q y x ∪ (R \ (P ∪ Q))) b := by
    intro u hu
    change flipAt a b σ b ≤ flipAt a b σ u
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (sub hm),flipAt_apply,Equiv.swap_apply_right]
      exact (right.trans_le (show σ x ≤ σ u from h.img.2 u hm)).le
    · have hr := (mem_sdiff.mp hm).1
      by_cases ub : u = b
      · rw [ub]
      have ua : u ≠ a := fun e => disjoint_right.mp k.disj hr (e.symm ▸ k.pos)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.right hr ub).le
  have mid : flipAt a b σ a < flipAt a b σ b := by simpa using k.img.mid
  refine ⟨⟨⟨⟨?_,ea⟩,eb⟩,?_⟩,?_⟩
  · intro u hu v hv
    exact lt_of_le_of_lt (ea u hu) (mid.trans_le (eb v hv))
  · intro u hu
    change flipAt a b σ u ≤ flipAt a b σ y
    rw [off _ (block_subset _ h.neg _ hu),off _ (mem_union_right _ h.neg)]
    exact h.img.1.2 u hu
  · intro u hu
    change flipAt a b σ x ≤ flipAt a b σ u
    rw [off _ (mem_union_left _ h.pos),off _ (sub hu)]
    exact h.img.2 u hu

def Within (σ : Ranking α) (x y : α) (L R : Finset α) : Prop :=
  ∃ a ∈ L, ∃ b ∈ R, Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

def nestingRatio (p q i j : ℕ) : ℚ := ((i:ℚ)*j) / (((p+i:ℕ):ℚ)*(q+j:ℕ))

theorem prob_image_within_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      nestingRatio P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  let I := L \ (P ∪ Q)
  let J := R \ (P ∪ Q)
  let U := block P x y ∪ I
  let V := block Q y x ∪ J
  let F (e : α × α) (σ : Ranking α) :=
    FourPins (flipAt e.1 e.2 σ) (block P x y) (block Q y x) U V y x e.1 e.2
  have start : prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      ∑ e ∈ I ×ˢ J, prob (F e) := by
    apply prob_le_sum
    rintro σ ⟨img,a,ha,b,hb,invert,left,right⟩
    have h := Gap.mk hd hx hy img
    have k := Gap.mk he ha hb invert
    have ai : a ∈ I := mem_sdiff.mpr ⟨ha,h.outside (left.trans invert.mid) right⟩
    have bj : b ∈ J := mem_sdiff.mpr ⟨hb,h.outside left (invert.mid.trans right)⟩
    exact ⟨(a,b),mem_product.mpr ⟨ai,bj⟩,h.nested_swap k left right⟩
  have each (e : α × α) (h : e ∈ I ×ˢ J) :
      prob (F e) = cost U.card V.card / ((U.card:ℚ)*V.card) / ((P.card:ℚ)*Q.card) := by
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ne1 : e.1 ∉ block P x y := fun hu => (mem_sdiff.mp ha).2 (block_subset _ hy _ hu)
    have ne2 : e.2 ∉ block Q y x := fun hv => (mem_sdiff.mp hb).2 (by
      rw [union_comm]; exact block_subset _ hx _ hv)
    let G (σ : Ranking α) := FourPins σ (block P x y) (block Q y x) U V y x e.1 e.2
    have val := prob_four_pins (show Disjoint U V from merged_disjoint hd hx hy he)
      (show block P x y ⊆ U from subset_union_left) (show block Q y x ⊆ V from subset_union_left)
      (mem_block _ _ _) (mem_block _ _ _) (mem_union_right _ ha) (mem_union_right _ hb) ne1 ne2
    rw [block_card hd hx hy,block_card hd.symm hy hx] at val
    exact (prob_flip e.1 e.2 G).trans val
  have u : U.card = P.card+I.card := merged_card hd hx hy L
  have v : V.card = Q.card+J.card := by
    simpa [V,J,union_comm Q P] using merged_card hd.symm hy hx R
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card_product,u,v,interleave_cost] at start
  apply start.trans_eq
  rw [prob_image hd hx hy]
  unfold nestingRatio I J
  push_cast
  ring

end
end Research.Modulus.SignedRows
end

section -- FormalRows.NestedCharge
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def saving (k : ℕ) : ℚ := if k = 3 then 23/56 else 13/30

theorem saving_pos (k : ℕ) : 0 < saving k := by unfold saving; split <;> norm_num

theorem saving_le (k : ℕ) : saving k ≤ 1 := by unfold saving; split <;> norm_num

private theorem outer_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j) :
    interleave k k i j ≤ 1 - saving k := by
  apply interleave_bound _ _ _ pos
  · exact sub_nonneg.mpr (saving_le _)
  all_goals rcases rank with rfl | rfl <;> norm_num [interleave,saving,Nat.choose]

set_option maxHeartbeats 1500000 in
private theorem inner_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j)
    (hi : i ≤ 3) (hj : j ≤ 3) :
    interleave k k i j * (1 + nestingRatio k k i j / 2) ≤ 1 - saving k := by
  rcases rank with rfl | rfl <;> interval_cases i <;> interval_cases j <;>
    first | omega | norm_num [interleave,saving,nestingRatio,Nat.choose]

variable {α ι : Type*} [DecidableEq α]

def Internal (P Q : Finset α) (x y : α) (L R : Finset α) : Prop :=
  x ∈ P ∧ y ∈ Q ∧ Fits P Q x y L R ∧
  (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0

def lost (s : Finset ι) (P Q : ι → Finset α) (i : ι) : ℚ :=
  ∑ x ∈ P i, ∑ y ∈ Q i, ∑ j ∈ s, ind (Internal (P i) (Q i) x y (P j) (Q j))

variable [Fintype α] {P Q L R : Finset α} {x y : α}

private theorem pin_pair (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (fit : Fits P Q x y L R)
    {k : ℕ} (pk : P.card = k) (qk : Q.card = k)
    (rank : k = 3 ∨ k = 4) (mark : Prop) (sizes : mark → L.card ≤ 4 ∧ R.card ≤ 4) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) +
      ind mark * prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) / 2 ≤
    prob (fun σ => Image σ P Q x y) *
      ((1-saving k) * cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card +
      saving k * ind (Internal P Q x y L R)) := by
  let i := (L \ (P ∪ Q)).card
  let j := (R \ (P ∪ Q)).card
  have sep := prob_image_sep_le hd hx hy he fit.pinL fit.pinR
  have nest := prob_image_within_le hd hx hy he
  rw [pk,qk] at sep nest
  apply le_trans (add_le_add sep
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nest (ind_nonneg mark))
      (by norm_num : (0:ℚ) ≤ 2)))
  let pr := prob (fun σ => Image σ P Q x y)
  have factor : pr * interleave k k i j * cost i j +
      ind mark * (pr * interleave k k i j * cost i j * nestingRatio k k i j) / 2 =
      pr * (interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j) := by
    ring
  rw [factor]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
  by_cases zero : i+j=0
  · rw [ind_true (show Internal P Q x y L R from ⟨hx,hy,fit,zero⟩)]
    change interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j ≤
      (1-saving k) * cost i j + saving k * 1
    obtain ⟨zi,zj⟩ := Nat.add_eq_zero_iff.mp zero
    rw [zi,zj]
    rcases rank with rfl | rfl <;> norm_num [interleave,nestingRatio,Nat.choose,cost,saving]
  have pos : 1 ≤ i+j := by omega
  apply le_add_of_le_of_nonneg _ (mul_nonneg (saving_pos _).le (ind_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
  by_cases h : mark
  · rw [ind_true h,one_mul]
    have bound {U : Finset α} {a : α} (ha : a ∈ U) (hu : a ∈ P ∪ Q) (l : U.card ≤ 4) :
        (U \ (P ∪ Q)).card ≤ 3 := by
      have sub : U \ (P ∪ Q) ⊆ U.erase a := by
        intro u h
        obtain ⟨i,j⟩ := mem_sdiff.mp h
        exact mem_erase.mpr ⟨fun e => j (e.symm ▸ hu),i⟩
      have c := card_le_card sub
      rw [card_erase_of_mem ha] at c
      omega
    exact inner_interleave rank pos (bound fit.pinL (mem_union_right _ hy) (sizes h).1)
      (bound fit.pinR (mem_union_left _ hx) (sizes h).2)
  · rw [ind_false h,zero_mul,zero_div,add_zero,mul_one]
    exact outer_interleave rank pos

variable {s t : Finset ι} {U V : ι → Finset α}

theorem pinned_deductions (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (sizes : ∀ j ∈ t, (U j).card ≤ 4 ∧ (V j).card ≤ 4)
    {i : ι} (hi : i ∈ s) (hx : x ∈ U i) (hy : y ∈ V i)
    {k : ℕ} (pk : (U i).card = k) (qk : (V i).card = k) (rank : k = 3 ∨ k = 4) :
    prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) +
      (∑ j ∈ t, prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))) / 2 ≤
    prob (fun σ => Image σ (U i) (V i) x y) *
      ((1-saving k) + saving k * ∑ j ∈ s, ind (Internal (U i) (V i) x y (U j) (V j))) := by
  classical
  let T := s.filter (fun j => Fits (U i) (V i) x y (U j) (V j))
  let C (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Sep σ (U j) (V j))
  let D (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))
  let B (j : ι) := ind (Internal (U i) (V i) x y (U j) (V j))
  let W := U i ∪ V i
  let ext (j : ι) := cost (U j \ W).card (V j \ W).card
  let pr := prob (fun σ => Image σ (U i) (V i) x y)
  have ts : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have hcross := fits_crossing (hd i hi) hx hy (cross.mono ts) fit
  have budget : ∑ j ∈ T, ext j ≤ 1 :=
    bollobas (fun j hj => (hd j (ts hj)).mono sdiff_subset sdiff_subset) hcross
  have cover : prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) ≤
      ∑ j ∈ T, C j := by
    apply prob_le_sum
    rintro σ ⟨im,j,hj,sep⟩
    have ne : i ≠ j := by
      intro e
      subst j
      exact lt_asymm im.mid (sep x hx y hy)
    have f := (Gap.mk (hd i hi) hx hy im).fits_sep (hd j hj)
      (cross j hj i hi ne.symm) (cross i hi j hj ne) sep
    exact ⟨j,mem_filter.mpr ⟨hj,f⟩,im,sep⟩
  have nested : (∑ j ∈ t, D j) = ∑ j ∈ T, ind (j ∈ t) * D j := by
    have zero (j : ι) (hj : j ∈ s) (no : j ∉ T) : D j = 0 := by
      unfold D prob
      have impossible (σ : Ranking α) : ¬ (Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j)) := by
        rintro ⟨im,a,ha,b,hb,m,l,r⟩
        have g := Gap.mk (hd i hi) hx hy im
        have g' := Gap.mk (hd j hj) ha hb m
        have ne : i ≠ j := by
          intro e
          subst j
          have eq := (im.pins m hx hy ha hb (hd i hi)).2
          exact l.ne (congrArg σ eq)
        exact no (mem_filter.mpr ⟨hj,g.fits_nested g' (cross j hj i hi ne.symm)
          (cross i hi j hj ne) l r⟩)
      simpa only [ind_false (impossible _)] using mean_const (Ω:=Ranking α) 0
    have e : T.filter (· ∈ t) ⊆ t := fun _ h => (mem_filter.mp h).2
    rw [← sum_subset e (f:=D) (by
      intro j hj nj
      exact zero j (sub hj) (fun u => nj (mem_filter.mpr ⟨u,hj⟩))),sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : j ∈ t <;> simp [h]
  change _ + (∑ j ∈ t, D j)/2 ≤ pr * ((1-saving k)+saving k * ∑ j ∈ s, B j)
  rw [nested]
  apply le_trans (add_le_add_left cover _)
  rw [sum_div,← sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ T, pr * ((1-saving k)*ext j + saving k*B j) := by
      apply sum_le_sum
      intro j hj
      exact pin_pair (hd i hi) hx hy (hd j (ts hj)) (fit j hj) pk qk rank (j ∈ t)
        (fun h => sizes j h)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
      exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (saving_le _)) budget)
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ts (fun _ _ _ => ind_nonneg _))
          (saving_pos _).le)

end
end Research.Modulus.SignedRows
end

section -- FormalRows.NestedTotal
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {U V : ι → Finset α}

def retained (s t : Finset ι) (U V : ι → Finset α) (i : ι) : ℚ :=
  prob (fun σ => Inverted σ (U i) (V i) ∧ ¬ Covered s U V σ) -
  (∑ j ∈ t, prob (fun σ => Nested σ (U i) (V i) (U j) (V j))) / 2

theorem retained_lower (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (sizes : ∀ j ∈ t, (U j).card ≤ 4 ∧ (V j).card ≤ 4)
    {i : ι} (hi : i ∈ s) {k : ℕ} (pk : (U i).card = k) (qk : (V i).card = k)
    (rank : k = 3 ∨ k = 4) :
    cost k k * saving k - (cost k k / ((k:ℚ)*k)) * saving k * lost s U V i ≤
      retained s t U V i := by
  let G (x y : α) (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))
  let C (x y : α) := prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ)
  let B (x y : α) := ∑ j ∈ s, ind (Internal (U i) (V i) x y (U j) (V j))
  let p := cost k k / ((k:ℚ)*k)
  have both (x : α) (hx : x ∈ U i) (y : α) (hy : y ∈ V i) :
      C x y + (∑ j ∈ t, G x y j) / 2 ≤
        p * (1-saving k) + p * saving k * B x y := by
    have d := pinned_deductions hd cross sub sizes hi hx hy pk qk rank
    rw [prob_image (hd i hi) hx hy, pk,qk,mul_add,← mul_assoc] at d
    exact d
  have inv := prob_inverted (hd i hi)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  rw [pk,qk] at inv
  have split := prob_split (fun σ => Inverted σ (U i) (V i)) (Covered s U V)
  rw [inv,image_inverted_split (hd i hi) (Covered s U V)] at split
  have within : (∑ j ∈ t, prob (fun σ => Nested σ (U i) (V i) (U j) (V j))) ≤
      ∑ x ∈ U i, ∑ y ∈ V i, ∑ j ∈ t, G x y j := by
    rw [sum_comm (s:=U i) (t:=V i)]
    simp_rw [sum_comm (s:=U i) (t:=t)]
    rw [sum_comm (s:=V i) (t:=t)]
    apply sum_le_sum
    intro j hj
    rw [← sum_product']
    apply prob_le_sum
    rintro σ ⟨x,hx,y,hy,a,ha,b,hb,img,inner,l,r⟩
    exact ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,img,a,ha,b,hb,inner,l,r⟩
  have total := sum_le_sum (s:=U i) (fun x hx =>
    sum_le_sum (s:=V i) (fun y hy => both x hx y hy))
  simp only [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,← mul_sum,pk,qk] at total
  have pp : (k : ℚ) * (k * (p * (1 - saving k))) = cost k k * (1-saving k) := by
    have kp : 0 < k := by omega
    unfold p
    field_simp
  rw [pp] at total
  change (∑ x ∈ U i, ∑ y ∈ V i, C x y) + _ = cost k k at split
  change cost k k * saving k - p * saving k *
    (∑ x ∈ U i, ∑ y ∈ V i, B x y) ≤ _
  unfold retained
  linarith

theorem retained_upper (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (w : ι → ℚ) (bounds : ∀ i ∈ t, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ t, w i * retained s t U V i ≤ 2 * slack s U V := by
  classical
  let term (i : ι) (σ : Ranking α) :=
    ind (Inverted σ (U i) (V i) ∧ ¬ Covered s U V σ) -
      (∑ j ∈ t, ind (Nested σ (U i) (V i) (U j) (V j))) / 2
  have point (σ : Ranking α) :
      ∑ i ∈ t, w i * term i σ ≤ 2 * ind (¬ Covered s U V σ) := by
    let T := t.filter (fun i => Inverted σ (U i) (V i))
    let g (i j : ι) := ind (Nested σ (U i) (V i) (U j) (V j))
    have st : T ⊆ t := filter_subset _ _
    have ss := st.trans sub
    have gn (i j : ι) : 0 ≤ g i j := ind_nonneg _
    by_cases cov : Covered s U V σ
    · rw [ind_false (not_not.mpr cov),mul_zero]
      apply sum_nonpos
      intro i hi
      apply mul_nonpos_of_nonneg_of_nonpos (bounds i hi).1
      unfold term
      rw [ind_false (fun h => h.2 cov),zero_sub]
      exact neg_nonpos.mpr (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by norm_num))
    rw [ind_true cov,mul_one]
    have active (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2
    have nested := nested_weight σ (fun i hi => hd i (ss hi)) (cross.mono ss)
      active w (fun i hi => bounds i (st hi))
    have outside (i : ι) (hi : i ∈ t) (hn : i ∉ T) : w i * term i σ ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (bounds i hi).1
      unfold term
      rw [ind_false (fun h => hn (mem_filter.mpr ⟨hi,h.1⟩)),zero_sub]
      exact neg_nonpos.mpr (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by norm_num))
    have smaller : ∑ i ∈ t, w i * term i σ ≤ ∑ i ∈ T, w i * term i σ := by
      rw [← sum_sdiff st,add_le_iff_nonpos_left]
      exact sum_nonpos fun i hi => outside i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    apply smaller.trans
    have each (i : ι) (hi : i ∈ T) :
        w i * term i σ ≤ w i - w i * (∑ j ∈ T, g i j) / 2 := by
      unfold term
      rw [ind_true (And.intro (active i hi) cov),mul_sub,mul_one,← mul_div_assoc]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg st (fun j _ _ => gn i j))
          (bounds i (st hi)).1) (by norm_num)) _
    apply (sum_le_sum each).trans
    rw [sum_sub_distrib,← sum_div]
    exact sub_le_iff_le_add.mpr nested
  have avg := mean_mono point
  rw [mean_sum,mean_mul] at avg
  have eq (i : ι) : mean (term i) = retained s t U V i := by
    have divmean (f : Ranking α → ℚ) :
        mean (fun σ => f σ / 2) = mean f / 2 := by
      unfold mean
      rw [← sum_div]
      ring
    unfold term retained prob
    rw [mean_sub,divmean,mean_sum]
  simp_rw [mean_mul,eq] at avg
  rw [slack_eq hd cross]
  exact avg

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Multiplicity
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem disp_block {L R : Finset (ZMod N)} {x y : ZMod N}
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) = disp L R - ((x-y)+(x-y)) := by
  have hn := disjoint_right.mp hd hy
  have hm := disjoint_left.mp hd hx
  simp only [disp,val_sum_id,block]
  rw [sum_insert (by simp [hn]),sum_insert (by simp [hm]),
    sum_erase_eq_sub hx, sum_erase_eq_sub hy]
  abel

theorem Board.no_exact_swap (board : Board A)
    {L R : Finset (ZMod N)} {x y : ZMod N} (hL : L ⊆ A) (hR : R ⊆ A)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) ≠ disp L R := by
  intro eq
  rw [disp_block hd hx hy] at eq
  have he : x+x = y+y := by
    have hz : (x-y)+(x-y) = 0 := sub_eq_self.mp eq
    calc
      x+x = (x-y)+(x-y)+(y+y) := by abel
      _ = y+y := by rw [hz,zero_add]
  exact disjoint_left.mp hd hx ((board.double _ (hL hx) _ (hR hy) he).symm ▸ hy)

variable [NeZero N]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Internal
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α ι : Type*} [DecidableEq α]

theorem Internal.reverse {P Q L R : Finset α} {x y : α}
    (h : Internal P Q x y L R) :
    block L y x ⊆ P ∧ block R x y ⊆ Q := by
  obtain ⟨hx,hy,f,e⟩ := h
  obtain ⟨left,right⟩ := f.internal e
  constructor
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hx
    · exact ((mem_block_iff.mp (left h)).resolve_left neq).2
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hy
    · exact ((mem_block_iff.mp (right h)).resolve_left neq).2

private theorem sum_change {S T : Finset α} {f : α → ℚ}
    (h : ∀ a, f a ≠ 0 → a ∈ S ∧ a ∈ T) :
    ∑ a ∈ S, f a = ∑ a ∈ T, f a := by
  have l : ∑ a ∈ S ∩ T, f a = ∑ a ∈ S, f a := by
    exact sum_subset inter_subset_left (fun a _ no =>
      Classical.byContradiction fun ne => no (mem_inter.mpr (h a ne)))
  have r : ∑ a ∈ S ∩ T, f a = ∑ a ∈ T, f a := by
    exact sum_subset inter_subset_right (fun a _ no =>
      Classical.byContradiction fun ne => no (mem_inter.mpr (h a ne)))
  exact l.symm.trans r

theorem lost_sum_eq (s t : Finset ι) (P Q : ι → Finset α) :
    ∑ i ∈ t, lost s P Q i =
      ∑ j ∈ s, ∑ x ∈ Q j, ∑ y ∈ P j, ∑ i ∈ t, ind (Internal (P i) (Q i) x y (P j) (Q j)) := by
  let g (i j : ι) (x y : α) := ind (Internal (P i) (Q i) x y (P j) (Q j))
  have changeXY (i j : ι) :
      ∑ x ∈ P i, ∑ y ∈ Q i, g i j x y = ∑ x ∈ Q j, ∑ y ∈ P j, g i j x y := by
    calc
      _ = ∑ x ∈ Q j, ∑ y ∈ Q i, g i j x y := by
        apply sum_change
        intro x hx
        by_contra bad
        apply hx
        apply sum_eq_zero
        intro y _
        exact ind_false (fun h => bad ⟨h.1,h.2.2.1.pinR⟩)
      _ = _ := by
        apply sum_congr rfl
        intro x _
        apply sum_change
        intro y hy
        by_contra bad
        exact hy (ind_false (fun h => bad ⟨h.2.1,h.2.2.1.pinL⟩))
  have one (i : ι) : lost s P Q i = ∑ j ∈ s, ∑ x ∈ Q j, ∑ y ∈ P j, g i j x y := by
    unfold lost
    simp_rw [sum_comm (s:=Q i) (t:=s)]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => changeXY i j
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  exact sum_comm

end

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.internal_lt (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {x y : ZMod N}
    (inte : Internal (P i) (Q i) x y (P j) (Q j)) :
    (P j).card < (P i).card := by
  obtain ⟨hx,hy,f,e⟩ := inte
  by_contra no
  have l := le_of_not_gt no
  have r : (Q i).card ≤ (Q j).card := by rwa [← bal i hi,← bal j hj]
  have eq := f.exact_of_size (h.disj i hi) hx hy e l r
  apply board.no_exact_swap (h.pos _ hi) (h.neg _ hi) (h.disj _ hi) hx hy
  rw [← eq.1, ← eq.2, h.shift i hi,h.shift j hj]

theorem Fixed.lost_three (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card)
    {i : ι} (hi : i ∈ s) (rank : (P i).card = 3) : lost s P Q i = 0 := by
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  apply sum_eq_zero
  intro j hj
  exact ind_false (fun u => (h.internal_lt board bal hi hj u).not_ge
    (rank.le.trans (large _ hj)))

/-- Given the inner rank-three row and the endpoints, subtract three
forced signs on each side. The two remaining labels are unique. -/
theorem Fixed.internal_count (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (sub : t ⊆ s) (rank : ∀ i ∈ t, (P i).card = 4)
    {j : ι} (hj : j ∈ s) (three : (P j).card = 3)
    {x y : ZMod N} (hx : x ∈ Q j) (hy : y ∈ P j) :
    ∑ i ∈ t, ind (Internal (P i) (Q i) x y (P j) (Q j)) ≤ 1 := by
  classical
  let K := t.filter (fun i => Internal (P i) (Q i) x y (P j) (Q j))
  have kt : K ⊆ t := filter_subset _ _
  have ks := kt.trans sub
  have both (i : ι) (hi : i ∈ K) := Internal.reverse (mem_filter.mp hi).2
  have low (i : ι) (hi : i ∈ K) := (both i hi).1
  have high (i : ι) (hi : i ∈ K) := (both i hi).2
  have reduced := (h.mono ks).strip low high
  rw [sum_ind_eq]
  norm_cast
  apply reduced.singleton_bound board
  · intro i hi
    rw [card_sdiff_of_subset (low i hi),rank i (kt hi),block_card (h.disj j hj) hy hx,three]
  · intro i hi
    rw [card_sdiff_of_subset (high i hi),← bal i (ks hi),rank i (kt hi),
        block_card (h.disj j hj).symm hx hy, ← bal j hj,three]

theorem Fixed.lost_four (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card)
    (sub : t ⊆ s) (rank : ∀ i ∈ t, (P i).card = 4) :
    ∑ i ∈ t, lost s P Q i ≤ ((s.filter (fun j => (P j).card = 3)).card : ℚ) * 9 := by
  rw [lost_sum_eq, ← sum_ind_eq,sum_mul]
  apply sum_le_sum
  intro j hj
  by_cases three : (P j).card = 3
  · rw [ind_true three,one_mul]
    have m := sum_le_sum (s:=Q j) (fun x hx =>
      sum_le_sum (s:=P j) (fun y hy => h.internal_count board bal sub rank hj three hx hy))
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← bal j hj,three] at m
    norm_num at m
    exact m
  · rw [ind_false three,zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    apply sum_eq_zero
    intro i hi
    apply ind_false
    intro u
    have := h.internal_lt board bal (sub hi) hj u
    have := rank i hi
    have := large j hj
    omega

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Large
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def rankRows {ι α : Type*} (s : Finset ι) (P : ι → Finset α) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

private theorem mass_relaxed {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
    2555/9792 * (1 - slack s P Q) +
      (1/64 - (2555/9792)/20) * (rankRows s P 3).card +
      (1/256 - (2555/9792)/70) * (rankRows s P 4).card := by
  unfold slack rankRows
  rw [sub_sub_cancel,← sum_ind_eq,← sum_ind_eq,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← bal i hi]
  by_cases three : (P i).card = 3
  · rw [three]
    norm_num [mass,cost,Nat.choose]
  by_cases four : (P i).card = 4
  · rw [four]
    norm_num [mass,cost,Nat.choose]
  rw [ind_false three,ind_false four,mul_zero,mul_zero,add_zero,add_zero,← ratio_mul_cost]
  have := large _ hi
  exact mul_le_mul_of_nonneg_right
    ((ratio_ten (show 10 ≤ (P i).card + (P i).card by omega)).trans (by norm_num)) (cost_pos _ _).le

set_option maxHeartbeats 800000 in
theorem Fixed.balanced_large (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (large : ∀ i ∈ s, 3 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 2555/9792 := by
  classical
  let L := rankRows s P 3
  let H := rankRows s P 4
  let T := L ∪ H
  let w (i : ι) : ℚ := if (P i).card = 3 then 1 else 210/949
  have ls : L ⊆ s := filter_subset _ _
  have hs : H ⊆ s := filter_subset _ _
  have sub : T ⊆ s := union_subset ls hs
  have three (i : ι) (hi : i ∈ L) := (mem_filter.mp hi).2
  have four (i : ι) (hi : i ∈ H) := (mem_filter.mp hi).2
  have disjoint : Disjoint L H := disjoint_left.mpr fun i hi hj =>
    (by have := three i hi; have := four i hj; omega)
  have size (i : ι) (hi : i ∈ T) : (P i).card ≤ 4 ∧ (Q i).card ≤ 4 := by
    rw [← bal _ (sub hi)]
    rcases mem_union.mp hi with a | b
    · rw [three i a]; omega
    · rw [four i b]; omega
  have cross := h.crossing_of_balanced board.valid bal
  have upper := retained_upper h.disj cross sub w (by
    intro i hi
    unfold w
    split <;> norm_num)
  have lower3 (i : ι) (hi : i ∈ L) :
      1/20 * (23/56) ≤ w i * retained s T P Q i := by
    have r := three i hi
    have le := retained_lower h.disj cross sub size (ls hi) r
      ((bal i (ls hi)).symm.trans r) (Or.inl rfl)
    rw [h.lost_three board bal large (ls hi) r] at le
    unfold w
    rw [if_pos r,one_mul]
    norm_num [cost,saving,Nat.choose] at le ⊢
    exact le
  have lower4 (i : ι) (hi : i ∈ H) :
      (210/949) * (1/70 * (13/30)) -
        ((210/949) * (1/70 / (4*4) * (13/30))) * lost s P Q i ≤ w i * retained s T P Q i := by
    have r := four i hi
    have le := retained_lower h.disj cross sub size (hs hi) r
      ((bal i (hs hi)).symm.trans r) (Or.inr rfl)
    have m := mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ 210/949 by norm_num)
    unfold w
    rw [if_neg (by omega)]
    rw [mul_sub,← mul_assoc] at m
    norm_num [cost,saving,Nat.choose] at m ⊢
    linarith only [m]
  have low := sum_le_sum lower3
  have high := sum_le_sum lower4
  rw [sum_const,nsmul_eq_mul] at low
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at high
  have internal := h.lost_four board bal large hs four
  have rest := mass_relaxed s P Q bal large
  rw [show T = L ∪ H from rfl,sum_union disjoint] at upper
  change _ ≤ (L.card:ℚ)*9 at internal
  change _ ≤ 2555/9792 * (1 - slack s P Q) +
    (1/64 - (2555/9792)/20) * L.card + (1/256 - (2555/9792)/70) * H.card at rest
  linarith only [low,high,upper,internal,rest]

end
end Research.Modulus.SignedRows
end

end Renneson

theorem solution : type_of% @Renneson.Research.Modulus.SignedRows.Fixed.balanced_large := @Renneson.Research.Modulus.SignedRows.Fixed.balanced_large
