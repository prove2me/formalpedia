-- Prove2me | solution 1 for Renneson.FormalCenters.centers_of_no_four
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:28:14.215696+00:00
-- url     : https://prove2.me/submissions/b192c867-2600-4e95-a3b9-0f9d9acbd0df

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_f3.hex_c3.Thm_Renneson_FormalCenters_centers
import Theorems.hex_b3.hex_a5.Thm_Renneson_FormalExchange_sharp_of_board
import Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference
import Theorems.hex_b3.hex_c4.Thm_Renneson_Research_Modulus_SignedRows_bollobas
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- FormalCuts.Words
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)

end

end
end FormalCuts
end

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

theorem Crossing.symm {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) : Crossing s Q P := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h j hj i hi hne.symm
  exact ⟨x,hy,hx⟩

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

theorem ratio_one {p q : ℕ} (h : 1 ≤ p+q) : ratio p q ≤ 1/2 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_three {p q : ℕ} (h : 3 ≤ p+q) : ratio p q ≤ 3/8 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_five {p q : ℕ} (h : 5 ≤ p+q) : ratio p q ≤ 5/16 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_seven {p q : ℕ} (h : 7 ≤ p+q) : ratio p q ≤ 35/128 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring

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

theorem Fixed.empty_singleton_bound (h : Fixed A s P Q z)
    (hp : ∀ i ∈ s, (P i).card = 0) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,hx⟩ := card_eq_one.mp (hq i hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (hq j hj)
  have pi := card_eq_zero.mp (hp i hi)
  have pj := card_eq_zero.mp (hp j hj)
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  simp [disp,pi,pj,hx,hy] at eq
  exact h.inj i hi j hj (pi.trans pj.symm) (by rw [hx,hy,eq])

variable [NeZero N]

theorem Fixed.image_bound23 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 2) (hq : ∀ i ∈ s, (Q i).card = 3)
    (σ : Ranking (ZMod N)) (active : ∀ i ∈ s, Inverted σ (P i) (Q i)) :
    s.card ≤ 3 := by
  classical
  by_contra no
  have hc := h.crossing board.valid (by
    intro i hi j hj
    rw [hp i hi, hq i hi, hp j hj, hq j hj])
  obtain ⟨i,hi,x,y,outer,strict⟩ := first_gap σ h.disj hc active (by omega)
  have sub := erase_subset i s
  obtain ⟨j,hj,a,b,gj,pins⟩ := first_pins σ (h.mono sub).disj (hc.mono sub)
    (fun j hj => active j (sub hj)) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨l,r⟩ := strict j (sub hj) (mem_erase.mp hj).1 a b gj
  have ax : x ≠ a := fun e => r.ne (congrArg σ e.symm)
  have by' : y ≠ b := fun e => l.ne (congrArg σ e)
  have rest := erase_subset j (s.erase i)
  have ss := rest.trans sub
  have fit (k : ι) (hk : k ∈ (s.erase i).erase j) : Fits (P i) (Q i) x y (P k) (Q k) := by
    obtain ⟨m,hm,n,hn,img⟩ := active k (ss hk)
    have gk := Gap.mk (h.disj _ (ss hk)) hm hn img
    have ne := (mem_erase.mp (rest hk)).1
    obtain ⟨l',r'⟩ := strict k (ss hk) ne m n gk
    exact outer.fits_nested gk (hc k (ss hk) i hi ne) (hc i hi k (ss hk) ne.symm) l' r'
  have low (k : ι) (hk : k ∈ (s.erase i).erase j) : ({y,b} : Finset _) ⊆ P k :=
    insert_subset (fit k hk).pinL
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).1)
  have high (k : ι) (hk : k ∈ (s.erase i).erase j) : ({x,a} : Finset _) ⊆ Q k :=
    insert_subset (fit k hk).pinR
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).2.1)
  have small := ((h.mono ss).strip low high).empty_singleton_bound (by
    intro k hk
    rw [card_sdiff_of_subset (low k hk), hp k (ss hk), card_pair by']) (by
    intro k hk
    rw [card_sdiff_of_subset (high k hk), hq k (ss hk), card_pair ax])
  rw [card_erase_of_mem hj, card_erase_of_mem hi] at small
  omega

/-- Two equal doubles in the same half of the usual residue interval coincide. -/
theorem double_half_inj {x y : ZMod N}
    (heq : x+x = y+y) (half : decide (x.val + x.val < N) = decide (y.val + y.val < N)) :
    x = y := by
  have h := congrArg ZMod.val heq
  rw [ZMod.val_add, ZMod.val_add] at h
  have lx := x.val_lt
  have ly := y.val_lt
  have cond : x.val+x.val < N ↔ y.val+y.val < N := by simpa using half
  apply ZMod.val_injective
  by_cases small : x.val+x.val < N
  · rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (cond.mp small)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (show N ≤ x.val+x.val by omega),
        Nat.mod_eq_sub_mod (show N ≤ y.val+y.val by omega),
        Nat.mod_eq_of_lt (show x.val+x.val-N < N by omega),
        Nat.mod_eq_of_lt (show y.val+y.val-N < N by omega)] at h
    omega

theorem Board.two_differences (board : Board A) {X Y : ι → ZMod N}
    (hx : ∀ i ∈ s, X i ∈ A) (hy : ∀ i ∈ s, Y i ∈ A)
    (hne : ∀ i ∈ s, X i ≠ Y i)
    (inj : ∀ i ∈ s, ∀ j ∈ s, X i = X j → Y i = Y j → i = j)
    (diff : ∀ i ∈ s, (X i-Y i)+(X i-Y i) = z) : s.card ≤ 2 := by
  let f (i : ι) := decide ((X i-Y i).val+(X i-Y i).val < N)
  have hf : Set.InjOn f (↑s : Set ι) := by
    intro i hi j hj same
    have eq := double_half_inj ((diff i hi).trans (diff j hj).symm) same
    have pair := board.difference (hx i hi) (hy i hi) (hx j hj) (hy j hj)
      (hne i hi) (hne j hj) eq
    exact inj i hi j hj pair.1 pair.2
  simpa using card_le_card_of_injOn (s:=s) (t:=(univ : Finset Bool)) f
    (fun _ _ => mem_univ _) hf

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

theorem prob_mult {s : Finset ι} {F : ι → Ω → Prop} (E : Ω → Prop) {k : ℕ}
    (cap : ∀ ω, ∀ t ⊆ s, (∀ i ∈ t, F i ω) → t.card ≤ k) :
    ∑ i ∈ s, prob (fun ω => F i ω ∧ E ω) ≤ (k:ℚ) * prob E := by
  classical
  unfold prob
  rw [← mean_sum, ← mean_mul]
  apply mean_mono
  intro ω
  by_cases h : E ω
  · simp only [h, and_true, ind_true, mul_one]
    rw [sum_ind_eq]
    exact_mod_cast cap ω _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  · simp [h]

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

theorem uncovered_bound (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    {k : ℕ} (cap : ∀ σ, ∀ u ⊆ t, (∀ i ∈ u, Inverted σ (P i) (Q i)) → u.card ≤ k) :
    ∑ i ∈ t, prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) ≤
      (k : ℚ) * slack s P Q := by
  rw [slack_eq hd hc]
  exact prob_mult _ cap

theorem image_covered {i : ι} {x y : α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    (hi : i ∈ s) (hx : x ∈ P i) (hy : y ∈ Q i)
    {c : ℚ} (cn : 0 ≤ c)
    (cap : ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      interleave (P i).card (Q i).card (P j \ (P i ∪ Q i)).card (Q j \ (P i ∪ Q i)).card ≤ c) :
    prob (fun σ => Image σ (P i) (Q i) x y ∧ Covered s P Q σ) ≤
      prob (fun σ => Image σ (P i) (Q i) x y) * c := by
  classical
  let U := P i ∪ Q i
  let T := s.filter (fun j => Fits (P i) (Q i) x y (P j) (Q j))
  have sub : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have ext := fits_crossing (hd i hi) hx hy (hc.mono sub) fit
  have budget := bollobas (fun j hj => (hd j (sub hj)).mono sdiff_subset sdiff_subset) ext
  let E (σ : Ranking α) := Image σ (P i) (Q i) x y
  calc
    _ ≤ ∑ j ∈ T, prob (fun σ => E σ ∧ Sep σ (P j) (Q j)) := by
      apply prob_le_sum
      rintro σ ⟨img,j,hj,sep⟩
      have ne : i ≠ j := by
        intro eq
        subst j
        exact lt_asymm img.mid (sep x hx y hy)
      have good := (Gap.mk (hd i hi) hx hy img).fits_sep (hd j hj)
        (hc j hj i hi ne.symm) (hc i hi j hj ne) sep
      exact ⟨j,mem_filter.mpr ⟨hj,good⟩,img,sep⟩
    _ ≤ ∑ j ∈ T, prob E * c * cost (P j \ U).card (Q j \ U).card := by
      apply sum_le_sum
      intro j hj
      have f := fit j hj
      exact (prob_image_sep_le (hd i hi) hx hy (hd j (sub hj)) f.pinL f.pinR).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cap j (sub hj) f) (prob_nonneg E)) (cost_pos _ _).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (prob_nonneg E) cn) budget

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

/-- The extra contribution of one marked row, allowing some exceptional swaps. -/
theorem one_image_charge {i : ι} (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (hc : Crossing s P Q) (hi : i ∈ s)
    (exception : α → α → Prop) {c : ℚ} (cn : 0 ≤ c)
    (a : interleave (P i).card (Q i).card 1 0 ≤ c)
    (b : interleave (P i).card (Q i).card 0 1 ≤ c)
    (ex : ∀ x ∈ P i, ∀ y ∈ Q i, ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0 → exception x y) :
    (((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y)) *
        ((cost (P i).card (Q i).card / ((P i).card * ((Q i).card:ℚ))) * (1-c)) ≤
      prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
  have count : ((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y) =
      ∑ x ∈ P i, ∑ y ∈ Q i, (1 - ind (exception x y)) := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [image_inverted_split (hd i hi) (fun σ => ¬ Covered s P Q σ),count,sum_mul]
  apply sum_le_sum
  intro x hx
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  by_cases bad : exception x y
  · rw [ind_true bad,sub_self,zero_mul]
    exact prob_nonneg _
  · rw [ind_false bad,sub_zero,one_mul,← prob_image (hd i hi) hx hy]
    have cap := image_covered hd hc hi hx hy cn (by
      intro j hj f
      apply interleave_bound cn a b
      exact Nat.one_le_iff_ne_zero.mpr (fun zero => bad (ex _ hx _ hy _ hj f zero)))
    have eq := prob_split (fun σ => Image σ (P i) (Q i) x y) (Covered s P Q)
    linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Swaps
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] {L R : Finset α} {x y : α}

omit [DecidableEq α] in
theorem sum_pairs (P Q : Finset α) (f : α → α → Prop)
    [DecidablePred (fun a : α × α => f a.1 a.2)] :
    (∑ x ∈ P, ∑ y ∈ Q, ind (f x y)) =
      (((P ×ˢ Q).filter (fun a => f a.1 a.2) : Finset (α × α)).card : ℚ) := by
  classical
  rw [← sum_ind_eq,sum_product]

section Cyclic
variable {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Board.swaps_at_most_two (board : Board A)
    {L R : Finset (ZMod N)} (hl : L ⊆ A) (hr : R ⊆ A) (hd : Disjoint L R)
    (z : ZMod N) :
    ∑ x ∈ L, ∑ y ∈ R, ind (disp (block L x y) (block R y x) = z) ≤ 2 := by
  classical
  rw [sum_pairs]
  norm_cast
  apply board.two_differences (X:=Prod.fst) (Y:=Prod.snd) (z:=disp L R-z)
  · exact fun _ hi => hl (mem_product.mp (mem_filter.mp hi).1).1
  · exact fun _ hi => hr (mem_product.mp (mem_filter.mp hi).1).2
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact fun eq => disjoint_left.mp hd hx (eq.symm ▸ hy)
  · exact fun _ _ _ _ a b => Prod.ext a b
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp mem
    rw [disp_block hd hx hy] at eq
    rw [← eq]
    abel

end Cyclic
end
end Research.Modulus.SignedRows
end

section -- FormalReduction.Affine
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

end Research.Modulus
end

section -- FormalCenters.Basic
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩

lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩

@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm

@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩

@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp

end
end FormalCenters
end

section -- FormalCenters.Anchors
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {z : ZMod M}

lemma ext_sub (A : Finset (ZMod M)) (g : ZMod M) : exterior A g ⊆ A :=
  fun _ h => (mem_ext.mp h).2.2

lemma Anchor.first_nonzero (h : Anchor A g) : g ≠ 0 := fun e => h.out (e ▸ h.one)

lemma Anchor.ne (h : Anchor A g) : 2*g ≠ g := by
  intro e
  exact h.first_nonzero (by linear_combination e)

end
end FormalCenters
end

section -- FormalReduction.Payment
namespace Research.Modulus
open Finset

/-- Two equivalent decompositions into core and exterior words
agree in both parts if the first word was squarefree. -/
theorem exterior_word_unique {N : ℕ} {A E : Finset (ZMod N)}
    (hv : Valid A) (hE : E ⊆ A)
    {C D U V : Multiset (ZMod N)}
    (inside : ∀ x ∈ C, x ∈ A) (outside : ∀ x ∈ C, x ∉ E)
    (paid : ∀ x ∈ D, x ∈ C) (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E)
    (core : C.Nodup) (sq : U.Nodup)
    (len : D.card + V.card = C.card + U.card)
    (sum : D.sum + V.sum = C.sum + U.sum) : D = C ∧ V = U := by
  have disj : Disjoint C U := Multiset.disjoint_left.mpr fun {x} hx hu => outside x hx (old x hu)
  have sub : C+U ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_add.mpr ⟨core,sq,disj⟩)).mpr
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x h
    · exact hE (old x h)
  have allowed : ∀ x ∈ D+V, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x (paid x h)
    · exact hE (new x h)
  have e := subword_eq_of_valid hv sub allowed (by simpa only [Multiset.card_add])
    (by simpa only [Multiset.sum_add])
  have eq := congrArg (fun w : Multiset (ZMod N) => w.filter (· ∈ E)) e
  have notin : ∀ x ∈ D, x ∉ E := fun x hx => outside x (paid x hx)
  simp only [Multiset.filter_add,Multiset.filter_eq_nil.mpr outside,
    Multiset.filter_eq_nil.mpr notin,Multiset.filter_eq_self.mpr old,
    Multiset.filter_eq_self.mpr new,zero_add] at eq
  rw [eq] at e
  exact ⟨add_right_cancel e,eq⟩

namespace Path

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

end Path
end Research.Modulus
end

section -- FormalCenters.Rules
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T P' Q' : Finset (ZMod M)} {m k n l : ℕ}

lemma Anchor.pay (h : Anchor A g) (hv : Valid A)
    {U V : Multiset (ZMod M)}
    (old : Supported (exterior A g) U) (new : Supported (exterior A g) V)
    (sq : U.Nodup) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (len : (U.card : ℤ) - V.card = a + b - 2)
    (sum : U.sum - V.sum = (2*a + b - 3) • g) :
    a = 1 ∧ b = 1 ∧ V = U := by
  let C : Multiset (ZMod M) := ↑[g,2*g]
  let D := Multiset.replicate a.toNat (2*g) + Multiset.replicate b.toNat g
  have inside (x : ZMod M) (hx : x ∈ C) : x ∈ A := by
    simp [C] at hx
    rcases hx with rfl | rfl
    · exact h.one
    · exact h.two
  have outside (x : ZMod M) (hx : x ∈ C) : x ∉ exterior A g := by
    simp [C] at hx
    rcases hx with rfl | rfl <;> simp
  have paid (x : ZMod M) (hx : x ∈ D) : x ∈ C := by
    rcases Multiset.mem_add.mp hx with hx|hx <;>
      rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len' : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (2*a+b) • g := by
    rw [← Int.toNat_of_nonneg ha,← Int.toNat_of_nonneg hb]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  have cs : C.sum = (3:ℤ) • g := by simp [C,zsmul_eq_mul]; ring
  have sum' : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨eq,same⟩ := exterior_word_unique hv (ext_sub A g) inside outside paid old new
    (by simp [C,h.ne.symm]) sq len' sum'
  have ea := congrArg (Multiset.count (2*g)) eq
  have eb := congrArg (Multiset.count g) eq
  simp [C,D,Multiset.count_replicate,h.ne,h.ne.symm] at ea eb
  exact ⟨by omega,by omega,same⟩

lemma Rule.displacement (h : Rule A g m k P Q) :
    disp P Q = -((2*(m:ℤ) - k) • g) := by
  rw [← h.diff,neg_sub]; rfl

lemma Rule.force (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1) (dj : Disjoint P Q') :
    m = n ∧ k = l ∧ Q.val + P'.val = P.val + Q'.val := by
  have sq : (P.val + Q'.val).Nodup := (P.disjUnion Q' dj).nodup
  have o := (Supported.of_sub r.src).add (Supported.of_sub t.dst)
  have f := (Supported.of_sub r.dst).add (Supported.of_sub t.src)
  have s := r.size
  have s' := t.size
  obtain ⟨eq,eq',word⟩ := h.pay hv o f sq
    (a:=1 + (n:ℤ) - m) (b:=1 + (k:ℤ) - l) (by omega) (by omega)
    (by rw [Multiset.card_add,Multiset.card_add]; simp only [← Finset.card_def]; omega)
    (by
      rw [Multiset.sum_add,Multiset.sum_add,
        show 2 * (1 + (n:ℤ) - m) + (1 + (k:ℤ) - l) - 3 =
          (2 * (n:ℤ) - l) - (2 * (m:ℤ) - k) by ring,sub_smul,← r.diff,← t.diff]
      abel)
  exact ⟨by omega,by omega,word⟩

lemma Rule.cross (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (dr : Disjoint P Q) (dt : Disjoint P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1)
    (distinct : P = P' → Q = Q' → False) : ∃ x ∈ P, x ∈ Q' := by
  by_contra f
  obtain ⟨rfl,rfl,_⟩ := r.force h hv t up dn (not_not.mp (mt not_disjoint_iff.mp f))
  have s := r.size
  have s' := t.size
  exact f (cross_of_disp hv (r.src.trans (ext_sub A g)) (r.dst.trans (ext_sub A g))
    (t.src.trans (ext_sub A g)) (t.dst.trans (ext_sub A g)) dr dt (by omega)
    (r.displacement.trans t.displacement.symm) distinct)

end
end FormalCenters
end

section -- FormalRows.Gain
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

/-- At one displacement the charge is 1/9 of each marked cost.
A second displacement reduces it to 2/27 of each marked cost. -/
theorem charge23 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (hp : ∀ i ∈ s, 2 ≤ (P i).card) (hq : ∀ i ∈ s, 3 ≤ (Q i).card)
    (hm : Fixed A t P Q z) (sub : t ⊆ s)
    (tp : ∀ i ∈ t, (P i).card = 2) (tq : ∀ i ∈ t, (Q i).card = 3)
    (d : ∀ j ∈ s, (P j).card = 2 → (Q j).card = 3 →
      disp (P j) (Q j) = z ∨ disp (P j) (Q j) = z') :
    (t.card : ℚ) * (if z' = z then 1/90 else 1/135) ≤ slack s P Q := by
  have upper := uncovered_bound (t:=t) (k:=3) h.disj hc (by
    intro σ u hu active
    exact (hm.mono hu).image_bound23 board (fun i hi => tp i (hu hi))
      (fun i hi => tq i (hu hi)) σ active)
  let bad (i : ι) (x y : ZMod N) := disp (block (P i) x y) (block (Q i) y x) = z'
  have lower (i : ι) (hi : i ∈ t) :
      3 * (if z' = z then 1/90 else 1/135) ≤
        prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
    have exc (x : ZMod N) (hx : x ∈ P i) (y : ZMod N) (hy : y ∈ Q i)
        (j : ι) (hj : j ∈ s) (f : Fits (P i) (Q i) x y (P j) (Q j))
        (e : (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0) : bad i x y := by
      have disj := hm.disj _ hi
      have pair := f.exact_of_size disj hx hy e ((tp _ hi).le.trans (hp _ hj))
        ((tq _ hi).le.trans (hq _ hj))
      have dj := d j hj (by rw [pair.1,block_card disj hx hy,tp _ hi])
        (by rw [pair.2,block_card disj.symm hy hx,tq _ hi])
      rw [pair.1,pair.2] at dj
      exact dj.resolve_left (fun u => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
        disj hx hy (u.trans (hm.shift i hi).symm))
    have ch := one_image_charge h.disj hc (sub hi) (bad i) (c:=2/3) (by norm_num)
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose])
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose]) exc
    rw [tp i hi,tq i hi] at ch
    norm_num [cost,Nat.choose] at ch
    split
    · next eq =>
      have no : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) = 0 := by
        apply sum_eq_zero
        intro x hx
        apply sum_eq_zero
        intro y hy
        exact ind_false (fun a => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
          (hm.disj i hi) hx hy ((show disp _ _ = z' from a).trans (eq.trans (hm.shift i hi).symm)))
      rw [no] at ch
      linarith
    · have u : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) ≤ 2 :=
        board.swaps_at_most_two (hm.pos i hi) (hm.neg i hi) (hm.disj i hi) z'
      linarith
  have total := (sum_le_sum lower).trans upper
  rw [sum_const,nsmul_eq_mul] at total
  push_cast at total
  linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Support
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} {s : Finset ι} {P Q : ι → Finset α} {i j : ι}

theorem Crossing.singleton (h : Crossing s P Q) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) {x : α} (eq : Q j = {x}) : x ∈ P i := by
  obtain ⟨y,hy,hx⟩ := h i hi j hj ne
  exact (show y = x by simpa [eq] using hx) ▸ hy

theorem Crossing.alone (h : Crossing s P Q) (hi : i ∈ s) (empty : P i = ∅) :
    s = {i} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hi,?_⟩
  intro j hj
  by_contra no
  obtain ⟨x,hx,_⟩ := h i hi j hj (Ne.symm no)
  simp [empty] at hx

theorem Crossing.pin [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Crossing s (fun i => P i \ X) (fun i => Q i \ Y) := by
  intro i hi j hj ne
  obtain ⟨x,a,b⟩ := h i hi j hj ne
  exact ⟨x,mem_sdiff.mpr ⟨a,fun e => disjoint_right.mp (hd j hj) b (hx j hj e)⟩,
    mem_sdiff.mpr ⟨b,fun e => disjoint_left.mp (hd i hi) a (hy i hi e)⟩⟩

theorem Crossing.forced (h : Crossing s P Q)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (one : (Q j).card = 1) : Q j ⊆ P i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  rw [hx,singleton_subset_iff]
  exact h.singleton hi hj ne hx

end
end Research.Modulus.SignedRows
end

section -- FormalCenters.Family
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {tags : Tags} {i : Inventory M} {m k : ℕ} {T : Finset (ZMod M)}

lemma mem_family :
    i ∈ family A g tags ↔ Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨_,m,k,_,r⟩ := h
  exact mem_product.mpr ⟨mem_powerset.mpr r.src,mem_powerset.mpr r.dst⟩

lemma family_rows (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows (exterior A g) (family A g tags) Prod.fst Prod.snd where
  pos i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.src
  neg i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.dst
  disj _ hi := (mem_family.mp hi).1
  inj _ _ _ _ p q := Prod.ext p q

lemma rows_A (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows A (family A g tags) Prod.fst Prod.snd where
  pos _ hi := ((family_rows A g tags).pos _ hi).trans (ext_sub A g)
  neg _ hi := ((family_rows A g tags).neg _ hi).trans (ext_sub A g)
  disj := (family_rows A g tags).disj
  inj _ _ _ _ p q := Prod.ext p q

lemma family_cross (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1) :
    Crossing (family A g tags) Prod.fst Prod.snd := by
  intro i hi j hj ne
  obtain ⟨di,m,k,ti,r⟩ := mem_family.mp hi
  obtain ⟨dj,n,l,tj,t⟩ := mem_family.mp hj
  obtain ⟨up,dn⟩ := close m k n l ti tj
  exact r.cross h hv t di dj up dn (fun a b => ne (Prod.ext a b))

lemma mem_band :
    i ∈ family A g (band m k) ↔ Disjoint i.1 i.2 ∧ Rule A g m k i.1 i.2 := by
  rw [mem_family]
  unfold band
  simp

end
end FormalCenters
end

section -- FormalCenters.High
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {i j : Inventory M}

lemma marked_props (h : Anchor A g) (hi : i ∈ marked A g) :
    1 ≤ i.1.card ∧ i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(4*g) := by
  have r := (mem_band.mp hi).2
  have s := r.size
  have d := r.displacement
  norm_num [zsmul_eq_mul] at d
  refine ⟨?_,by omega,d⟩
  by_contra! p
  obtain ⟨x,hx⟩ := card_eq_one.mp (show i.2.card = 1 by omega)
  have xA := (rows_A A g (band 3 2)).neg _ hi (show x ∈ i.2 by simp [hx])
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),hx] at d
  have same : x = 4*g := by simpa [disp] using d
  exact h.four (same ▸ xA)

lemma rise_others (hi : i ∈ family A g rise) (unmarked : i ∉ marked A g) :
    (i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(5*g)) ∨ i.2.card = i.1.card + 2 := by
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => unmarked (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_cases e : k = 2
  · exact .inr (by omega)
  · have m4 : m = 4 := by omega
    have k3 : k = 3 := by omega
    subst m k
    have d := r.displacement
    norm_num [zsmul_eq_mul] at d
    exact .inl ⟨by omega,d⟩

lemma rise_cross (h : Anchor A g) (hv : Valid A) :
    Crossing (family A g rise) Prod.fst Prod.snd :=
  family_cross h hv (by unfold rise; intros; omega)

lemma rise_pin (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g) (one : j.1.card = 1) :
    ∃ a, ∀ i ∈ family A g rise, a ∈ i.2 := by
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  refine ⟨a,?_⟩
  intro i hi
  obtain ⟨_,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  by_contra hn
  have d : Disjoint j.1 i.2 := by simp [ha,hn]
  have := ((mem_band.mp hj).2.force h hv r (by omega) (by omega) d).2.1
  omega

lemma rise_pos (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g)
    (hi : i ∈ family A g rise) (gain : i.2.card = i.1.card + 1) : 1 ≤ i.1.card := by
  by_cases hi' : i ∈ marked A g
  · exact (marked_props h hi').1
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => hi' (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_contra! p
  have d : Disjoint i.1 j.2 := by rw [card_eq_zero.mp (show i.1.card = 0 by omega)]; simp
  have := (r.force h hv (mem_band.mp hj).2 (by omega) (by omega) d).2.1
  omega

end
end FormalCenters
end

section -- FormalRows.Patterns
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

theorem pair_of_member {L : Finset α} {x : α} (size : L.card = 2) (hx : x ∈ L) :
    ∃ y, x ≠ y ∧ L = {x,y} := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,size])
  exact ⟨y,fun eq => notMem_erase x L (by rw [e,eq]; simp),by rw [← e,insert_erase hx]⟩

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

end
end
end Research.Modulus.SignedRows
end

section -- FormalRows.CellC
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A X Y : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

theorem Rows.pin (h : Rows A s P Q) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Rows A s (fun i => P i \ X) (fun i => Q i \ Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi),← sdiff_union_of_subset (hx j hj),p])
    (by rw [← sdiff_union_of_subset (hy i hi),← sdiff_union_of_subset (hy j hj),q])

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Weights
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} [DecidableEq ι]
variable {A X Y : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

def coeff (C : Finset ι) (i : ι) : ℚ := if i ∈ C then 2 else 1

def weighted (s C : Finset ι) (P Q : ι → Finset (ZMod N)) : ℚ :=
  ∑ i ∈ s, coeff C i * mass (P i).card (Q i).card

theorem weighted_bound [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) {c : ℚ} (nonneg : 0 ≤ c)
    (bound : ∀ i ∈ s, coeff C i * ratio (P i).card (Q i).card ≤ c) :
    weighted s C P Q ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right nonneg (bollobas hd cross)

theorem weighted_strip (C : Finset ι) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    weighted s C P Q =
      mass X.card Y.card * weighted s C (fun i => P i \ X) (fun i => Q i \ Y) := by
  unfold weighted
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm,← mass_remove,card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

theorem weighted_one [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) (positive : ∀ i ∈ s, i ∈ C → 1 ≤ (P i).card + (Q i).card) :
    weighted s C P Q ≤ 1 := by
  apply weighted_bound hd cross (by norm_num)
  intro i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [if_pos ci]
    linarith [ratio_one (positive i hi ci)]
  rw [if_neg ci,one_mul]
  exact ratio_from (k:=0) (by norm_num) (by norm_num) (Nat.zero_le _)

structure Mixed (A : Finset (ZMod N)) (s C : Finset ι) (P Q : ι → Finset (ZMod N))
    (z z' : ZMod N) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  small : ∀ i ∈ s, i ∈ C →
    1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z
  other : ∀ i ∈ s, i ∉ C →
    ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2

omit [DecidableEq ι] in
theorem Mixed.mono (h : Mixed A s C P Q z z') (sub : t ⊆ s) : Mixed A t C P Q z z' :=
  ⟨h.toRows.mono sub,h.board,h.cross.mono sub,fun i hi => h.small i (sub hi),
    fun i hi => h.other i (sub hi)⟩

theorem Mixed.gain (h : Mixed A s C P Q z z') (i : ι) (hi : i ∈ s) :
    (P i).card + 1 ≤ (Q i).card := by
  by_cases ci : i ∈ C
  · exact (h.small i hi ci).2.1.ge
  rcases h.other i hi ci with ⟨e,_⟩ | e <;> omega

omit [DecidableEq ι] in
theorem Mixed.strip_one (h : Mixed A s C P Q z z') (hx : ∀ i ∈ s, X ⊆ P i)
    (hy : ∀ i ∈ s, Y ⊆ Q i) (a : X.card = 1) (b : Y.card = 1)
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) :
    Mixed A s C (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) (z' - disp X Y) := by
  refine ⟨h.toRows.pin hx hy,h.board,h.cross.pin h.disj hx hy,?_,?_⟩
  · intro i hi ci
    obtain ⟨_,g,d⟩ := h.small i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi),d]
    have := large i hi ci
    exact ⟨by omega,by omega,rfl⟩
  · intro i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi)]
    have := card_le_card (hx i hi)
    rcases h.other i hi ci with ⟨g,d⟩ | g
    · exact Or.inl ⟨by omega,by rw [d]⟩
    · exact Or.inr (by omega)

theorem Mixed.pinned [NeZero N] (h : Mixed A s C P Q z z')
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    weighted s C P Q ≤ 1/2 := by
  obtain ⟨x,p⟩ := pin
  have hx (i : ι) (_ : i ∈ s) : (∅ : Finset _) ⊆ P i := empty_subset _
  have hy (i : ι) (hi : i ∈ s) : ({x} : Finset _) ⊆ Q i := singleton_subset_iff.mpr (p i hi)
  have bound := weighted_one (C:=C) (h.toRows.pin hx hy).disj (h.cross.pin h.disj hx hy) (by
    intro i hi ci
    rw [sdiff_empty]
    exact (positive i hi (h.small i hi ci).2.1).trans (Nat.le_add_right _ _))
  rw [weighted_strip C hx hy,card_empty,card_singleton,
    show mass 0 1 = 1/2 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.WeightedLarge
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

theorem Mixed.large (h : Mixed A s C P Q z z') (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    weighted s C P Q ≤ 135/232 := by
  let T := s.filter (fun i => i ∈ C ∧ (P i).card = 2)
  have sub : T ⊆ s := filter_subset _ _
  have tp (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.2
  have tc (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.1
  have tq (i : ι) (hi : i ∈ T) : (Q i).card = 3 := by
    rw [(h.small i (sub hi) (tc i hi)).2.1,tp i hi]
  have marked : Fixed A T P Q z :=
    ⟨h.toRows.mono sub,fun i hi => (h.small i (sub hi) (tc i hi)).2.2⟩
  have size (i : ι) (hi : i ∈ s) : 3 ≤ (Q i).card := by
    have := big i hi
    have := h.gain i hi
    omega
  have charge := charge23 h.toRows h.board h.cross big size marked sub tp tq (z':=z') (by
    intro i hi p q
    by_cases ci : i ∈ C
    · exact Or.inl (h.small i hi ci).2.2
    rcases h.other i hi ci with ⟨_,e⟩ | e
    · exact Or.inr e
    · omega)
  have slack_bound : (T.card : ℚ) * (1/135) ≤ slack s P Q := by
    apply le_trans _ charge
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split <;> norm_num
  have bound : weighted s C P Q ≤ 135/232 * (1 - slack s P Q + T.card * (1/135)) := by
    unfold slack T weighted
    rw [sub_sub_cancel,← sum_ind_eq,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have := big i hi
    have := h.gain i hi
    by_cases mark : i ∈ C ∧ (P i).card = 2
    · rw [ind_true mark,coeff,if_pos mark.1,(h.small i hi mark.1).2.1,mark.2]
      norm_num [mass,cost,Nat.choose]
    rw [ind_false mark,zero_mul,add_zero,← ratio_mul_cost,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
    rw [coeff]
    by_cases ci : i ∈ C
    · rw [if_pos ci]
      have ne : (P i).card ≠ 2 := fun e => mark ⟨ci,e⟩
      linarith [ratio_seven (show 7 ≤ (P i).card + (Q i).card by omega)]
    · rw [if_neg ci,one_mul]
      exact (ratio_one (by omega)).trans (by norm_num)
  linarith only [slack_bound,bound]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.WeightedSmall
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i j : ι}

omit [NeZero N] [DecidableEq ι] in
theorem Mixed.small_positions (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    ∃ X Y : Finset (ZMod N), X.card = 2 ∧ Y.card = 2 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨_,gi,ei⟩ := h.small i hi ci
  obtain ⟨_,gj,ej⟩ := h.small j hj cj
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have iy := h.cross.symm.singleton hi hj ne hy
  have jx := h.cross.symm.singleton hj hi ne.symm hx
  have xi : x ∈ P i := by simp [hx]
  have yj : y ∈ P j := by simp [hy]
  have xy : x ≠ y := fun e => disjoint_left.mp (h.disj i hi) xi (e.symm ▸ iy)
  obtain ⟨u,yu,ui⟩ := pair_of_member (show (Q i).card = 2 by omega) iy
  obtain ⟨v,xv,vj⟩ := pair_of_member (show (Q j).card = 2 by omega) jx
  have uv : u ≠ v := by
    intro same
    rw [hx,ui] at ei
    rw [hy,vj] at ej
    simp [disp,yu,xv] at ei ej
    rw [same] at ei
    apply xy
    exact h.board.double _ (h.pos _ hi xi) _ (h.pos _ hj yj) (by linear_combination ei - ej)
  refine ⟨{u,v},{x,y},card_pair uv,card_pair xy,?_⟩
  intro k hk ki kj
  have kx := h.cross.symm.singleton hk hi ki hx
  have ky := h.cross.symm.singleton hk hj kj hy
  have ku : u ∈ P k := by
    obtain ⟨a,ak,ai⟩ := h.cross k hk i hi ki
    rw [ui,mem_insert,mem_singleton] at ai
    rcases ai with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak ky)
    · exact ak
  have kv : v ∈ P k := by
    obtain ⟨a,ak,aj⟩ := h.cross k hk j hj kj
    rw [vj,mem_insert,mem_singleton] at aj
    rcases aj with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak kx)
    · exact ak
  exact ⟨insert_subset ku (singleton_subset_iff.mpr kv),insert_subset kx (singleton_subset_iff.mpr ky)⟩

theorem Mixed.two_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    weighted s C P Q ≤ 9/16 := by
  obtain ⟨X,Y,x,y,pin⟩ := h.small_positions hi ci one hj cj two ne
  let t := s \ {i,j}
  have sub : t ⊆ s := sdiff_subset
  have fixed (k : ι) (hk : k ∈ t) : X ⊆ P k ∧ Y ⊆ Q k := by
    have no := (mem_sdiff.mp hk).2
    simp only [mem_insert,mem_singleton,not_or] at no
    exact pin k (sub hk) no.1 no.2
  have hx (k : ι) (hk : k ∈ t) := (fixed k hk).1
  have hy (k : ι) (hk : k ∈ t) := (fixed k hk).2
  have g := h.mono sub
  have rest := weighted_one (C:=C) (g.toRows.pin hx hy).disj (g.cross.pin g.disj hx hy) (by
    intro k hk ck
    have := (g.small k hk ck).2.1
    have := card_le_card (hx k hk)
    rw [card_sdiff_of_subset (hx k hk),card_sdiff_of_subset (hy k hk),x,y]
    omega)
  have bound : weighted t C P Q ≤ 1/16 := by
    rw [weighted_strip C hx hy,x,y,show mass 2 2 = 1/16 by norm_num [mass]]
    linarith
  have split : weighted s C P Q = weighted t C P Q + weighted {i,j} C P Q :=
    (sum_sdiff (show ({i,j} : Finset _) ⊆ s from insert_subset hi (singleton_subset_iff.mpr hj))).symm
  have part : weighted {i,j} C P Q = 1/2 := by
    unfold weighted
    rw [sum_pair ne,(h.small i hi ci).2.1,(h.small j hj cj).2.1,one,two]
    norm_num [coeff,ci,cj,mass]
  rw [split,part]
  linarith

theorem Mixed.after_one (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) :
    weighted (s.erase i) C P Q ≤ 3/8 := by
  have sub := erase_subset i s
  have pin (k : ι) (hk : k ∈ s.erase i) :=
    h.cross.symm.forced (sub hk) hi (mem_erase.mp hk).1 one
  have empty (k : ι) (_ : k ∈ s.erase i) : (∅ : Finset _) ⊆ P k := empty_subset _
  have g := h.mono sub
  have bound : weighted (s.erase i) C (fun k => P k \ ∅) (fun k => Q k \ P i) ≤ 3/4 := by
    apply weighted_bound (g.toRows.pin empty pin).disj (g.cross.pin g.disj empty pin) (by norm_num)
    intro k hk
    have ne := (mem_erase.mp hk).1
    rw [coeff,sdiff_empty,card_sdiff_of_subset (pin k hk),one]
    have gain := g.gain k hk
    by_cases ck : k ∈ C
    · rw [if_pos ck]
      have := large k (sub hk) ck ne
      linarith [ratio_three (show 3 ≤ (P k).card + ((Q k).card - 1) by omega)]
    · rw [if_neg ck,one_mul]
      obtain ⟨x,hx,_⟩ := h.cross k (sub hk) i hi ne
      have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
      exact (ratio_one (by omega)).trans (by norm_num)
  rw [weighted_strip C empty pin,card_empty,one,show mass 0 1 = 1/2 by norm_num [mass]]
  linarith

theorem Mixed.coarse (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 5/8 := by
  by_cases small : ∃ i ∈ s, i ∈ C ∧ (P i).card = 1
  · obtain ⟨i,hi,ci,one⟩ := small
    by_cases extra : ∃ j ∈ s, j ∈ C ∧ (P j).card = 1 ∧ j ≠ i
    · obtain ⟨j,hj,cj,two,ne⟩ := extra
      exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)
    have rest := h.after_one hi one (by
      intro j hj cj ne
      have := (h.small j hj cj).1
      by_contra! no
      exact extra ⟨j,hj,cj,by omega,ne⟩)
    have split : weighted s C P Q = 1/4 + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
      norm_num [coeff,ci,mass]
    linarith
  apply weighted_bound h.disj h.cross (by norm_num)
  intro i hi
  have := h.gain i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [if_pos ci]
    have := (h.small i hi ci).1
    have ne : (P i).card ≠ 1 := fun e => small ⟨i,hi,ci,e⟩
    linarith [ratio_five (show 5 ≤ (P i).card + (Q i).card by omega)]
  · rw [if_neg ci,one_mul]
    exact (ratio_one (by omega)).trans (by norm_num)

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Weighted
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i : ι}

theorem Mixed.one_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) : weighted s C P Q ≤ 9/16 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨u,v,_,pair⟩ := card_eq_two.mp (show (Q i).card = 2 by rw [(h.small i hi ci).2.1,one])
  let L := (s.erase i).filter (fun k => u ∈ P k)
  let R := (s.erase i).filter (fun k => u ∉ P k)
  have part (t : Finset ι) (sub : t ⊆ s.erase i) (a : ZMod N) (fix : ∀ k ∈ t, a ∈ P k) :
      weighted t C P Q ≤ 5/32 := by
    have incl := sub.trans (erase_subset i s)
    have pin (k : ι) (hk : k ∈ t) : ({a} : Finset _) ⊆ P k := singleton_subset_iff.mpr (fix k hk)
    have neg (k : ι) (hk : k ∈ t) : ({x} : Finset _) ⊆ Q k :=
      singleton_subset_iff.mpr (h.cross.symm.singleton (incl hk) hi (mem_erase.mp (sub hk)).1 hx)
    have residual := (h.mono incl).strip_one pin neg (card_singleton _) (card_singleton _)
      (fun k hk ck => large k (incl hk) ck (mem_erase.mp (sub hk)).1)
    rw [weighted_strip C pin neg,card_singleton,card_singleton,
      show mass 1 1 = 1/4 by norm_num [mass]]
    linarith only [residual.coarse]
  have left := part L (filter_subset _ _) u (fun _ hk => (mem_filter.mp hk).2)
  have right := part R (filter_subset _ _) v (by
    intro k hk
    obtain ⟨mem,notu⟩ := mem_filter.mp hk
    obtain ⟨ne,sk⟩ := mem_erase.mp mem
    obtain ⟨y,yk,yi⟩ := h.cross k sk i hi ne
    rw [pair,mem_insert,mem_singleton] at yi
    rcases yi with rfl | rfl
    · exact False.elim (notu yk)
    · exact yk)
  have split : weighted s C P Q = 1/4 + (weighted L C P Q + weighted R C P Q) := by
    unfold weighted L R
    rw [sum_filter_add_sum_filter_not,← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
    norm_num [coeff,ci,mass]
  linarith only [split,left,right]

theorem Mixed.none_small (h : Mixed A s C P Q z z')
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) : weighted s C P Q ≤ 135/232 := by
  by_cases big : ∀ i ∈ s, 2 ≤ (P i).card
  · exact h.large big
  push Not at big
  obtain ⟨i,hi,tiny⟩ := big
  have ci : i ∉ C := fun c => (not_le.mpr tiny) (large i hi c)
  rcases show (P i).card = 0 ∨ (P i).card = 1 by omega with zero | one
  · have eq := h.cross.alone hi (card_eq_zero.mp zero)
    unfold weighted
    rw [eq,sum_singleton,coeff,if_neg ci]
    rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,zero]
  · have rest := h.after_one hi one (fun j hj cj _ => large j hj cj)
    have size : mass (P i).card (Q i).card ≤ 1/8 := by
      rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,one]
    have split : weighted s C P Q = mass (P i).card (Q i).card + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,coeff,if_neg ci,one_mul]
    linarith only [rest,size,split]

theorem Mixed.high (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 135/232 := by
  by_cases large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card
  · exact h.none_small large
  push Not at large
  obtain ⟨i,hi,ci,sm⟩ := large
  have one : (P i).card = 1 := by have := (h.small i hi ci).1; omega
  by_cases rest : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card
  · exact (h.one_small hi ci one rest).trans (by norm_num)
  push Not at rest
  obtain ⟨j,hj,cj,ne,low⟩ := rest
  have two : (P j).card = 1 := by have := (h.small j hj cj).1; omega
  exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)

theorem weighted_high (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 135/232 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).high

theorem weighted_pinned (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2)
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 1/2 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).pinned pin positive

end
end Research.Modulus.SignedRows
end

section -- FormalCenters.Result
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable [NeZero M]

theorem center_costs (board : Board A) : CenterCosts A where
  sharp := sharp_of_board board
  general g h := weighted_high (C:=marked A g) (z:=-(4*g)) (z':=-(5*g))
    (rows_A A g rise) board (rise_cross h board.valid) (fun _ _ => marked_props h)
    (fun _ hi => rise_others hi)
  pinned g h _i hi one := weighted_pinned (C:=marked A g) (z:=-(4*g)) (z':=-(5*g))
    (rows_A A g rise) board (rise_cross h board.valid) (fun _ _ => marked_props h)
    (fun _ hj => rise_others hj) (rise_pin h board.valid hi one)
    (fun _ hj => rise_pos h board.valid hi hj)

theorem centers_of_no_four (board : Board A) (short : M < 2^A.card) (noFour : NoFour A) :
    SixBound A ∧ FewPaths A :=
  centers board short noFour fun c => center_costs (shift_board board c)

end
end FormalCenters
end

end Renneson

theorem solution : type_of% @Renneson.FormalCenters.centers_of_no_four := @Renneson.FormalCenters.centers_of_no_four
