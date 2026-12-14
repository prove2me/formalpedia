-- Prove2me | solution 1 for Renneson.Research.Modulus.SignedRows.Face.scores
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:25:36.214765+00:00
-- url     : https://prove2.me/submissions/703fdb83-4d22-468e-97a5-51a4ce86541f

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
import Theorems.hex_c7.hex_e6.Thm_Renneson_Research_Modulus_SignedRows_mass_s4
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

section Mean
variable {Ω ι : Type*} [Fintype Ω]

end Mean

variable {α : Type*} [Fintype α] [DecidableEq α]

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

variable [DecidableEq α]

theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q)
    {c : ℚ} (hc : 0 ≤ c) (hr : ∀ i ∈ s, ratio (P i).card (Q i).card ≤ c) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost]
      exact mul_le_mul_of_nonneg_right (hr i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right hc (bollobas hd h)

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

theorem ratio_two_except {p q : ℕ} (h : 2 ≤ p+q) (no : ¬(p = 1 ∧ q = 1)) :
    ratio p q ≤ 3/8 := by
  by_cases big : 3 ≤ p+q
  · exact ratio_three big
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]

theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring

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

theorem Fixed.symm (h : Fixed A s P Q z) : Fixed A s Q P (-z) where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj eq eq' := h.inj i hi j hj eq' eq
  shift i hi := by rw [← h.shift i hi]; exact (neg_sub _ _).symm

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

section -- FormalRows.Charging
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {Ω ι : Type*} [Fintype Ω]

theorem sum_ind_eq (s : Finset ι) (G : ι → Prop) [DecidablePred G] :
    (∑ i ∈ s, ind (G i)) = ((s.filter G).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : G i <;> simp [h]

end

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {P Q : ι → Finset α}

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Small
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Gain
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

theorem mass_comm (p q : ℕ) : mass p q = mass q p := by
  unfold mass
  rw [Nat.add_comm]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Cube
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

variable {s t : Finset ι} {P Q : ι → Finset α} {C T D : Finset α} {i : ι}

theorem mem_chosen : i ∈ chosen s P Q C T ↔ i ∈ s ∧ Matches C T (P i) (Q i) :=
  mem_filter

theorem chosen_subset : chosen s P Q C T ⊆ s := filter_subset _ _

theorem Matches.negative {L R : Finset α} (h : Matches C T L R) : R ∩ C ⊆ C \ T := by
  intro x hx
  obtain ⟨hr,hc⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨hc,disjoint_left.mp h.2 hr⟩

theorem Matches.symm {L R : Finset α} (h : Matches C T L R) :
    Matches C (C \ T) R L := by
  refine ⟨h.negative,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hy
  exact hn (h.1 (mem_inter.mpr ⟨hx,hc⟩))

theorem chosen_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
    chosen s Q P C (C \ T) = chosen s P Q C T := by
  ext i
  rw [mem_chosen,mem_chosen]
  refine and_congr_right (fun _ => ⟨?_,fun h => h.symm⟩)
  intro h
  have eq : C \ (C \ T) = T := by
    ext x
    simp only [mem_sdiff]
    specialize @ht x
    tauto
  simpa only [eq] using h.symm

omit [DecidableEq α] in
theorem total_symm (s : Finset ι) (P Q : ι → Finset α) : total s Q P = total s P Q :=
  sum_congr rfl fun _ _ => mass_comm _ _

theorem trim_disjoint {i : ι} (h : Disjoint (P i) (Q i)) (C : Finset α) :
    Disjoint (trim C P i) (trim C Q i) := h.mono sdiff_subset sdiff_subset

theorem Crossing.chosen (h : Crossing s P Q) (C T : Finset α) :
    Crossing (SignedRows.chosen s P Q C T) (trim C P) (trim C Q) := by
  apply (h.mono chosen_subset).strip
  intro i hi j hj x hpi hqj hc
  exact disjoint_left.mp (mem_chosen.mp hj).2.2 hqj
    ((mem_chosen.mp hi).2.1 (mem_inter.mpr ⟨hpi,hc⟩))

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.trim_of_common (h : Fixed A s U V z) {X Y C : Finset (ZMod N)}
    (hx : ∀ i ∈ s, U i ∩ C = X) (hy : ∀ i ∈ s, V i ∩ C = Y) :
    Fixed A s (trim C U) (trim C V) (z - disp X Y) := by
  have strip := h.strip (X:=X) (Y:=Y)
    (fun i hi => by rw [← hx i hi]; exact inter_subset_left)
    (fun i hi => by rw [← hy i hi]; exact inter_subset_left)
  have a (i : ι) (hi : i ∈ s) : trim C U i = U i \ X := by
    rw [trim,← hx i hi,sdiff_inter_self_left]
  have b (i : ι) (hi : i ∈ s) : trim C V i = V i \ Y := by
    rw [trim,← hy i hi,sdiff_inter_self_left]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [a i hi]; exact strip.pos i hi
  · intro i hi
    rw [b i hi]; exact strip.neg i hi
  · intro i hi
    rw [a i hi,b i hi]; exact strip.disj i hi
  · intro i hi j hj p q
    rw [a i hi,a j hj] at p
    rw [b i hi,b j hj] at q
    exact strip.inj i hi j hj p q
  · intro i hi
    rw [a i hi,b i hi]; exact strip.shift i hi

theorem Rows.trim_of_crossing (h : Rows A s U V) {C : Finset (ZMod N)}
    (hc : Crossing s (trim C U) (trim C V)) :
    Rows A s (trim C U) (trim C V) where
  pos i hi := sdiff_subset.trans (h.pos _ hi)
  neg i hi := sdiff_subset.trans (h.neg _ hi)
  disj i hi := trim_disjoint (h.disj _ hi) _
  inj i hi j hj p _ := by
    by_contra no
    obtain ⟨x,hx,hy⟩ := hc i hi j hj no
    rw [p] at hx
    exact disjoint_left.mp (trim_disjoint (h.disj _ hj) _) hx hy

end
end
end Research.Modulus.SignedRows
end

section -- FormalRows.Patterns
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def Five (a b c d e : α) : Prop :=
  Four a b c d ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e

def Clash (L R S T : Finset α) : Prop :=
  (¬ Disjoint L T) ∧ (¬ Disjoint S R) ∧ (Disjoint L S ∨ Disjoint R T)

theorem pair_of_member {L : Finset α} {x : α} (size : L.card = 2) (hx : x ∈ L) :
    ∃ y, x ≠ y ∧ L = {x,y} := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,size])
  exact ⟨y,fun eq => notMem_erase x L (by rw [e,eq]; simp),by rw [← e,insert_erase hx]⟩

theorem pair_disj {L R : Finset α} {a b c d : α}
    (hl : L.card = 2) (hr : R.card = 2) (disj : Disjoint L R)
    (el : L = {a,b}) (er : R = {c,d}) : Four a b c d := by
  subst L R
  have ab : a ≠ b := by rintro rfl; simp at hl
  have cd : c ≠ d := by rintro rfl; simp at hr
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at disj
  unfold Four
  grind only

theorem pair_eq_or {x y u v : α} :
    ({x,y} : Finset α) = {u,v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    have := h.le
    have := h.ge
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at *
    grind only
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact pair_comm _ _

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Pairs.cross (h : Pairs A s P Q z) : Crossing s P Q :=
  h.crossing_of_balanced h.board.valid (fun i hi => (h.left i hi).trans (h.right i hi).symm)

theorem Pairs.clash (h : Pairs A s P Q z) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) : Clash (P i) (Q i) (P j) (Q j) := by
  refine ⟨not_disjoint_iff.mpr (h.cross i hi j hj ne),
    not_disjoint_iff.mpr (h.cross j hj i hi ne.symm),?_⟩
  by_contra! no
  obtain ⟨x,xi,xj⟩ := not_disjoint_iff.mp no.1
  obtain ⟨y,yi,yj⟩ := not_disjoint_iff.mp no.2
  classical
  have sub : ({i,j} : Finset ι) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have pin := (h.toFixed.mono sub).strip (X:={x}) (Y:={y})
    (by simpa using And.intro xi xj)
    (by simpa using And.intro yi yj)
  have size := pin.singleton_bound h.board
    (by
      intro k hk
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (by simp at hk; rcases hk with rfl|rfl <;> assumption),
        h.left k (sub hk)])
    (by
      intro k hk
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (by simp at hk; rcases hk with rfl|rfl <;> assumption),
        h.right k (sub hk)])
  rw [card_pair ne] at size
  omega

theorem Pairs.label (h : Pairs A s P Q z) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    ∃ a b c d e f, Four a b c d ∧ Four c e a f ∧
      P i = {a,b} ∧ Q i = {c,d} ∧ P j = {c,e} ∧ Q j = {a,f} := by
  obtain ⟨a,ai,aj⟩ := h.cross i hi j hj ne
  obtain ⟨c,cj,ci⟩ := h.cross j hj i hi ne.symm
  obtain ⟨b,_,b'⟩ := pair_of_member (h.left i hi) ai
  obtain ⟨d,_,d'⟩ := pair_of_member (h.right i hi) ci
  obtain ⟨e,_,e'⟩ := pair_of_member (h.left j hj) cj
  obtain ⟨f,_,f'⟩ := pair_of_member (h.right j hj) aj
  exact ⟨a,b,c,d,e,f,pair_disj (h.left i hi) (h.right i hi) (h.disj i hi) b' d',
    pair_disj (h.left j hj) (h.right j hj) (h.disj j hj) e' f',b',d',e',f'⟩

theorem Pairs.shared (h : Pairs A s P Q z) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (share : ¬ Disjoint (Q i) (Q j)) :
    ∃ a b c d e, Five a b c d e ∧
      P i = {a,b} ∧ Q i = {c,d} ∧ P j = {c,e} ∧ Q j = {a,d} := by
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ne
  have sep := (h.clash hi hj ne).2.2.resolve_right share
  rw [pi,pj] at sep
  rw [qi,qj] at share
  have df : d = f := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at share
    unfold Four at *
    grind only
  subst f
  refine ⟨a,b,c,d,e,?_,pi,qi,pj,qj⟩
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at sep
  unfold Five Four at *
  grind only

end
end
end Research.Modulus.SignedRows
end

section -- FormalRows.Third
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] {a b c d e f : α} {L R S T : Finset α}

def TripleChoices (a b c d e : α) (L R : Finset α) : Prop :=
  (L = {a,c} ∧ R = {b,e}) ∨ (L = {a,d} ∧ R = {b,e}) ∨
  (L = {b,d} ∧ R = {a,e}) ∨ (L = {c,d} ∧ R = {b,e}) ∨
  (L = {d,e} ∧ R = {b,c}) ∨ (d ∈ L ∧ Disjoint L {a,b,c,e} ∧
    (R = {a,c} ∨ R = {a,e} ∨ R = {b,c} ∨ R = {b,e}))

set_option maxHeartbeats 1500000 in
theorem third_shared (h : Five a b c d e) (l : L.card = 2) (r : R.card = 2)
    (dj : Disjoint L R) (i : Clash {a,b} {c,d} L R) (j : Clash {c,e} {a,d} L R) :
    TripleChoices a b c d e L R := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp l
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp r
  simp only [Five,Four,TripleChoices,Clash,pair_eq_or,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton] at *
  grind (splits := 36) only

theorem third_inside (h : TripleChoices a b c d e L R) : R ⊆ {a,b,c,e} := by
  unfold TripleChoices at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl|rfl|rfl|rfl⟩ <;>
    simp [insert_subset_iff,singleton_subset_iff]

def AtPair (L R : Finset α) (a b c d : α) : Prop := L = {a,b} ∧ R = {c,d}

theorem fourth_shared (_h : Five a b c d e) (k : TripleChoices a b c d e L R)
    (m : TripleChoices a b c d e S T) (cros : Clash L R S T) :
    ((AtPair L R a c b e ∧ AtPair S T b d a e) ∨
     (AtPair S T a c b e ∧ AtPair L R b d a e)) ∨
    ((AtPair L R a c b e ∧ AtPair S T d e b c) ∨
     (AtPair S T a c b e ∧ AtPair L R d e b c)) ∨
    ((AtPair L R b d a e ∧ AtPair S T d e b c) ∨
     (AtPair S T b d a e ∧ AtPair L R d e b c)) := by
  have ki : ¬ Disjoint L {a,b,c,e} := fun no => cros.1 (no.mono_right (third_inside m))
  have mi : ¬ Disjoint S {a,b,c,e} := fun no => cros.2.1 (no.mono_right (third_inside k))
  unfold TripleChoices at k m
  unfold AtPair
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,bad,_⟩
  all_goals try exact False.elim (ki bad)
  all_goals rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,bad,_⟩
  all_goals try exact False.elim (mi bad)
  all_goals simp only [Five,Four,Clash,pair_eq_or,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton] at *
  all_goals grind only

end
end Research.Modulus.SignedRows
end

section -- FormalRows.RankTwo
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Board.no_four (h : Board A) {x a b c d : ZMod N} (hx : x ∈ A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (four : Four a b c d) (ne : x ≠ a) : 4*x ≠ a+b+c+d := by
  intro eq
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := four
  have sub : ({a,b,c,d} : Finset _) ⊆ A := by
    simp [insert_subset_iff,singleton_subset_iff,ha,hb,hc,hd]
  have equal : Multiset.replicate 4 x = ({a,b,c,d} : Finset _).val := by
    apply subword_eq_of_valid h.valid (val_le_iff.mpr sub)
    · intro y hy
      exact (Multiset.mem_replicate.mp hy).2.symm ▸ hx
    · simp [ab,ac,ad,bc,bd,cd]
    · rw [Multiset.sum_replicate,val_sum_id]
      simp [ab,ac,ad,bc,bd,cd,nsmul_eq_mul,eq,add_assoc]
  have mem : a ∈ Multiset.replicate 4 x := by rw [equal]; simp
  exact ne (Multiset.mem_replicate.mp mem).2.symm

theorem disp_pair {a b c d : ZMod N} (ab : a ≠ b) (cd : c ≠ d) :
    disp {a,b} {c,d} = a+b-(c+d) := by simp [disp,ab,cd]

theorem Pairs.no_four (h : Pairs A s P Q z) {i j k l : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (share : ¬ Disjoint (Q i) (Q j)) : False := by
  obtain ⟨a,b,c,d,e,five,pi,qi,pj,qj⟩ := h.shared hi hj ij share
  have labels := And.intro (h.pos i hi) (And.intro (h.neg i hi) (h.pos j hj))
  simp only [pi,qi,pj,insert_subset_iff,singleton_subset_iff] at labels
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,_,he⟩ := labels
  have each (r : ι) (hr : r ∈ s) (ir : i ≠ r) (jr : j ≠ r) :
      TripleChoices a b c d e (P r) (Q r) :=
    third_shared five (h.left r hr) (h.right r hr) (h.disj r hr)
      (by rw [← pi,← qi]; exact h.clash hi hr ir)
      (by rw [← pj,← qj]; exact h.clash hj hr jr)
  have choices := fourth_shared five (each k hk ik jk) (each l hl il jl) (h.clash hk hl kl)
  obtain ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩ := five
  have i' := h.shift i hi
  have j' := h.shift j hj
  rw [pi,qi,disp_pair ab cd] at i'
  rw [pj,qj,disp_pair ce ad] at j'
  have combine {u v w x u' v' w' x' : ZMod N}
      (row : (AtPair (P k) (Q k) u v w x ∧ AtPair (P l) (Q l) u' v' w' x') ∨
        (AtPair (P l) (Q l) u v w x ∧ AtPair (P k) (Q k) u' v' w' x'))
      (uv : u ≠ v) (wx : w ≠ x) (uv' : u' ≠ v') (wx' : w' ≠ x') :
      u+v-(w+x) = z ∧ u'+v'-(w'+x') = z := by
    have e1 := h.shift k hk
    have e2 := h.shift l hl
    rcases row with ⟨⟨p,q⟩,⟨r,t⟩⟩|⟨⟨p,q⟩,⟨r,t⟩⟩
    · rw [p,q,disp_pair uv wx] at e1
      rw [r,t,disp_pair uv' wx'] at e2
      exact ⟨e1,e2⟩
    · rw [p,q,disp_pair uv wx] at e2
      rw [r,t,disp_pair uv' wx'] at e1
      exact ⟨e2,e1⟩
  rcases choices with row | row | row
  · obtain ⟨k',l'⟩ := combine row ac be bd ae
    apply h.board.no_four ha hb hc hd he ⟨bc,bd,be,cd,ce,de⟩ ab
    linear_combination i' - j' + k' - l'
  · obtain ⟨k',l'⟩ := combine row ac be de bc
    apply h.board.no_four hc ha hb hd he ⟨ab,ad,ae,bd,be,de⟩ ac.symm
    linear_combination -i' + j' + k' - l'
  · obtain ⟨k',l'⟩ := combine row bd ae de bc
    apply h.board.no_four hd ha hb hc he ⟨ab,ac,ae,bc,be,ce⟩ ad.symm
    linear_combination -i' - j' + k' + l'

theorem Pairs.count (h : Pairs A s P Q z) : s.card ≤ 3 := by
  by_contra! no
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := three_lt_card.mp no
  obtain ⟨x,xi,xj⟩ := h.cross i hi j hj ij
  obtain ⟨y,yi,yk⟩ := h.cross i hi k hk ik
  obtain ⟨w,wi,wl⟩ := h.cross i hi l hl il
  have cases : x = y ∨ x = w ∨ y = w := by
    obtain ⟨u,v,_,pair⟩ := card_eq_two.mp (h.left i hi)
    simp only [pair,mem_insert,mem_singleton] at xi yi wi
    grind only
  rcases cases with rfl | rfl | rfl
  · exact h.no_four hj hk hi hl jk ij.symm jl ik.symm kl il (not_disjoint_iff.mpr ⟨_,xj,yk⟩)
  · exact h.no_four hj hl hi hk jl ij.symm jk il.symm kl.symm ik (not_disjoint_iff.mpr ⟨_,xj,wl⟩)
  · exact h.no_four hk hl hi hj kl ik.symm jk.symm il.symm jl.symm ij (not_disjoint_iff.mpr ⟨_,yk,wl⟩)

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

theorem Crossing.pin_pos (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) [DecidableEq α] :
    Crossing s (fun i => P i \ X) Q := by
  simpa using h.pin hd hx (Y:=∅) (fun _ _ => empty_subset _)

theorem Crossing.forced (h : Crossing s P Q)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (one : (Q j).card = 1) : Q j ⊆ P i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  rw [hx,singleton_subset_iff]
  exact h.singleton hi hj ne hx

theorem Crossing.support_one [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 1 ≤ (P i).card + (Q i).card) : total s P Q ≤ 1/2 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_one (big i hi))

theorem Crossing.support_three [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 3 ≤ (P i).card + (Q i).card) : total s P Q ≤ 3/8 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_three (big i hi))

def Opposite (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ (P i).card = 1 ∧ (Q i).card = 1 ∧ P j = Q i ∧ Q j = P i

theorem Crossing.support_two [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 2 ≤ (P i).card + (Q i).card)
    (no : ¬ Opposite s P Q) : total s P Q ≤ 3/8 := by
  classical
  by_cases small : ∃ i ∈ s, (P i).card = 1 ∧ (Q i).card = 1
  · obtain ⟨i,hi,p,q⟩ := small
    have sub := erase_subset i s
    have x (j : ι) (hj : j ∈ s.erase i) : Q i ⊆ P j :=
      h.forced (sub hj) hi (mem_erase.mp hj).1 q
    have y (j : ι) (hj : j ∈ s.erase i) : P i ⊆ Q j :=
      h.symm.forced (sub hj) hi (mem_erase.mp hj).1 p
    have pinned := (h.mono sub).pin (fun j hj => hd j (sub hj)) x y
    have bound := pinned.support_one
      (fun j hj => (hd j (sub hj)).mono sdiff_subset sdiff_subset) (by
        intro j hj
        rw [card_sdiff_of_subset (x j hj),card_sdiff_of_subset (y j hj),p,q]
        have := card_le_card (x j hj)
        have := card_le_card (y j hj)
        by_contra low
        exact no ⟨i,hi,j,sub hj,(mem_erase.mp hj).1.symm,p,q,
          (eq_of_subset_of_card_le (x j hj) (by omega)).symm,
          (eq_of_subset_of_card_le (y j hj) (by omega)).symm⟩)
    unfold total at *
    rw [← add_sum_erase s _ hi,sum_mass_strip x y,p,q,show mass 1 1 = 1/4 by norm_num [mass]]
    linarith
  · apply mass_bound hd h (by norm_num)
    exact fun i hi => ratio_two_except (big i hi) (fun a => small ⟨i,hi,a⟩)

theorem no_opposite_of_unique (unique : ∀ i ∈ s, ∀ j ∈ s,
    (P i).card = 1 → (Q i).card = 1 → (P j).card = 1 → (Q j).card = 1 → i = j) :
    ¬ Opposite s P Q := by
  rintro ⟨i,hi,j,hj,ne,p,q,a,b⟩
  exact ne (unique i hi j hj p q (a ▸ q) (b ▸ p))

end
end Research.Modulus.SignedRows
end

section -- FormalRows.High
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α ι : Type*} [DecidableEq α] {C T U L R : Finset α}
variable {s : Finset ι} {P Q : ι → Finset α}

theorem Matches.size (h : Matches C T L R) (sub : T ⊆ C) :
    (L ∩ C).card + (R ∩ C).card ≤ C.card := by
  have := card_le_card h.1
  have := card_le_card h.negative
  have := card_le_card sub
  have := card_sdiff_of_subset sub
  omega

theorem Matches.full (h : Matches C T L R) (sub : T ⊆ C)
    (size : C.card ≤ (L ∩ C).card + (R ∩ C).card) :
    L ∩ C = T ∧ R ∩ C = C \ T := by
  have := card_le_card h.1
  have := card_le_card h.negative
  have := card_le_card sub
  have := card_sdiff_of_subset sub
  exact ⟨eq_of_subset_of_card_le h.1 (by omega),eq_of_subset_of_card_le h.negative (by omega)⟩

theorem trim_card (C : Finset α) (P : ι → Finset α) (i : ι) :
    (trim C P i).card + (P i ∩ C).card = (P i).card :=
  card_sdiff_add_card_inter _ _

theorem Crossing.comparable (h : Crossing s P Q) (sub : T ⊆ U)
    {i j : ι} (hi : i ∈ SignedRows.chosen s P Q C T) (hj : j ∈ SignedRows.chosen s P Q C U) (ne : i ≠ j) :
    ∃ x ∈ trim C P i, x ∈ trim C Q j := by
  obtain ⟨si,pi,_⟩ := mem_chosen.mp hi
  obtain ⟨sj,_,qj⟩ := mem_chosen.mp hj
  obtain ⟨x,hx,hy⟩ := h i si j sj ne
  have outside : x ∉ C := fun a => disjoint_left.mp qj hy (sub (pi (mem_inter.mpr ⟨hx,a⟩)))
  exact ⟨x,mem_sdiff.mpr ⟨hx,outside⟩,mem_sdiff.mpr ⟨hy,outside⟩⟩

end

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.symm (h : High A s P Q z) : High A s Q P (-z) :=
  ⟨h.toFixed.symm,h.board,fun i hi => (h.bal i hi).symm,fun i hi => h.bal i hi ▸ h.big i hi⟩

theorem High.cross (h : High A s P Q z) : Crossing s P Q :=
  h.crossing_of_balanced h.board.valid h.bal

theorem High.rows (h : High A s P Q z) (C T : Finset (ZMod N)) :
    Rows A (chosen s P Q C T) (trim C P) (trim C Q) :=
  (h.toRows.mono chosen_subset).trim_of_crossing (h.cross.chosen C T)

theorem High.fill (_h : High A s P Q z) (sub : T ⊆ C) (hi : i ∈ SignedRows.chosen s P Q C T)
    (small : C.card + (trim C P i).card + (trim C Q i).card ≤ (P i).card + (Q i).card) :
    P i ∩ C = T ∧ Q i ∩ C = C \ T := by
  apply (mem_chosen.mp hi).2.full sub
  have := trim_card C P i
  have := trim_card C Q i
  omega

theorem Fixed.residual (h : Fixed A s P Q z) (C : Finset (ZMod N)) (hi : i ∈ s) :
    disp (trim C P i) (trim C Q i) = z - disp (P i ∩ C) (Q i ∩ C) := by
  rw [← h.shift i hi,← disp_strip inter_subset_left inter_subset_left,
    sdiff_inter_self_left,sdiff_inter_self_left]
  rfl

theorem Fixed.same_residual (h : Fixed A s P Q z) (hi : i ∈ s) (hj : j ∈ s)
    (p : P i ∩ C = P j ∩ C) (q : Q i ∩ C = Q j ∩ C) :
    disp (trim C P i) (trim C Q i) = disp (trim C P j) (trim C Q j) := by
  rw [h.residual C hi,h.residual C hj,p,q]

theorem Rows.unique_small (h : Rows A s P Q) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s)
    (pi : (P i).card = 1) (qi : (Q i).card = 1)
    (pj : (P j).card = 1) (qj : (Q j).card = 1)
    (same : disp (P i) (Q i) = disp (P j) (Q j)) : i = j := by
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) pi qi pj qj same
  exact h.inj i hi j hj eq.1 eq.2

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Sites
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

variable [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α} {C T X Y : Finset α}
variable {V : Finset (Finset α)} {i : ι}

omit [DecidableEq α] in
theorem Meets.symm (h : Meets s P Q X Y) : Meets s Q P Y X :=
  fun i hi => (h i hi).symm

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Cell
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def marksA (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :=
  (small22 s P Q).filter (fun i => n i = 3)

def marksB (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card + (Q i).card = 3)

def HasC (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, (P i).card = 1 ∧ (Q i).card = 1

section
variable {s : Finset ι} {P Q : ι → Finset α} {n : ι → ℕ} {i : ι}

theorem mem_A : i ∈ marksA s P Q n ↔
    i ∈ s ∧ (P i).card = 2 ∧ (Q i).card = 2 ∧ n i = 3 := by
  simp only [marksA,small22,mem_filter,and_assoc]

theorem mem_B : i ∈ marksB s P Q ↔ i ∈ s ∧ (P i).card + (Q i).card = 3 :=
  mem_filter

theorem marksA_symm (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :
    marksA s Q P n = marksA s P Q n := by ext; simp only [mem_A]; tauto

theorem marksB_symm (s : Finset ι) (P Q : ι → Finset α) :
    marksB s Q P = marksB s P Q := by ext; simp only [mem_B,add_comm]

theorem hasC_symm (s : Finset ι) (P Q : ι → Finset α) :
    HasC s Q P ↔ HasC s P Q := by simp only [HasC,and_comm]

theorem score_symm (s : Finset ι) (P Q : ι → Finset α) :
    score s Q P = score s P Q := by rw [score,total_symm,score]

end

variable {N : ℕ} {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

structure Cell (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  rank : ∀ i ∈ s, 3 ≤ n i
  lp : ∀ i ∈ s, (P i).card + 1 ≤ n i
  lq : ∀ i ∈ s, (Q i).card + 1 ≤ n i
  lower : ∀ i ∈ s, 2*n i ≤ (P i).card + (Q i).card + 4
  full : ∃ z, ∀ i ∈ s, 2*n i = (P i).card + (Q i).card + 4 → disp (P i) (Q i) = z

theorem Cell.symm (h : Cell A s P Q n) : Cell A s Q P n where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj p q := h.inj i hi j hj q p
  board := h.board
  cross := h.cross.symm
  rank := h.rank
  lp := h.lq
  lq := h.lp
  lower i hi := by rw [add_comm (Q i).card]; exact h.lower i hi
  full := by
    obtain ⟨z,f⟩ := h.full
    refine ⟨-z,?_⟩
    intro i hi eq
    rw [add_comm (Q i).card] at eq
    rw [← f _ hi eq]
    exact (neg_sub _ _).symm

theorem Cell.B_size (h : Cell A s P Q n) (hi : i ∈ marksB s P Q) :
    n i = 3 ∧ (((P i).card = 2 ∧ (Q i).card = 1) ∨ ((P i).card = 1 ∧ (Q i).card = 2)) := by
  obtain ⟨si,e⟩ := mem_B.mp hi
  have := h.rank i si
  have := h.lower i si
  have := h.lp i si
  have := h.lq i si
  omega

theorem Cell.support (h : Cell A s P Q n) (hi : i ∈ s) :
    2 ≤ (P i).card + (Q i).card := by
  have := h.rank i hi
  have := h.lower i hi
  omega

theorem Cell.unique_C (h : Cell A s P Q n) (hi : i ∈ s) (hj : j ∈ s)
    (pi : (P i).card = 1) (qi : (Q i).card = 1)
    (pj : (P j).card = 1) (qj : (Q j).card = 1) : i = j := by
  obtain ⟨z,f⟩ := h.full
  have := h.rank i hi
  have := h.lower i hi
  have := h.rank j hj
  have := h.lower j hj
  exact h.toRows.unique_small h.board hi hj pi qi pj qj
    ((f _ hi (by omega)).trans (f _ hj (by omega)).symm)

theorem Cell.basic [NeZero N] (h : Cell A s P Q n) : SignedRows.score s P Q ≤ 4 := by
  have bound := h.cross.support_two h.disj (fun _ hi => h.support hi)
    (no_opposite_of_unique (fun _ hi _ hj => h.unique_C hi hj))
  unfold SignedRows.score
  linarith

theorem Cell.A_count (h : Cell A s P Q n) (fixed : Fixed A (marksA s P Q n) P Q z) :
    (marksA s P Q n).card ≤ 3 :=
  (show Pairs A (marksA s P Q n) P Q z from
    ⟨fixed,h.board,fun _ hi => (mem_A.mp hi).2.1,fun _ hi => (mem_A.mp hi).2.2.1⟩).count

theorem Cell.A_cost [NeZero N] (h : Cell A s P Q n) : (marksA s P Q n).card ≤ 6 := by
  have sub : marksA s P Q n ⊆ s := fun _ hi => (mem_A.mp hi).1
  have bound := bollobas (fun i hi => h.disj i (sub hi)) (h.cross.mono sub)
  have eq (i : ι) (hi : i ∈ marksA s P Q n) : cost (P i).card (Q i).card = 1/6 := by
    obtain ⟨_,p,q,_⟩ := mem_A.mp hi
    norm_num [p,q,cost,Nat.choose]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at bound
  have : ((marksA s P Q n).card : ℚ) ≤ 6 := by linarith
  exact_mod_cast this

theorem Cell.score_marked [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    SignedRows.score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  have bound := mass_s4 h.toRows h.board h.cross big fixed sub
  unfold SignedRows.score total
  linarith

theorem Cell.score_large [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card) :
    SignedRows.score s P Q ≤ (marksA s P Q n).card := by
  obtain ⟨z,f⟩ := h.full
  let t := (small22 s P Q).filter (fun i => n i ≠ 3)
  have sub : t ⊆ small22 s P Q := filter_subset _ _
  have sub' : t ⊆ s := sub.trans (filter_subset _ _)
  have fixed : Fixed A t P Q z := by
    refine ⟨h.toRows.mono sub',?_⟩
    intro i hi
    obtain ⟨mem,ne⟩ := mem_filter.mp hi
    obtain ⟨si,p,q⟩ := mem_filter.mp mem
    have := h.rank i si
    have := h.lower i si
    exact f _ si (by omega)
  have card : (marksA s P Q n).card + t.card = (small22 s P Q).card :=
    card_filter_add_card_filter_not (fun i => n i = 3)
  have cast : ((marksA s P Q n).card : ℚ) + t.card = (small22 s P Q).card := by exact_mod_cast card
  linarith [h.score_marked big fixed sub]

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

theorem Crossing.closed {α : Type*} {L R : ι → Finset α} (h : Crossing s L R)
    (hd : ∀ i ∈ s, Disjoint (L i) (R i)) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (qi : (R i).card = 1) (pj : (L j).card = 1) :
    ∀ k ∈ s, k = i ∨ k = j := by
  have eq := eq_of_subset_of_card_le (h.forced hj hi ne.symm qi) (le_of_eq (pj.trans qi.symm))
  intro k hk
  by_contra! no
  have a := h.forced hk hi no.1 qi
  have b := h.symm.forced hk hj no.2 pj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R i).card by omega)
  exact disjoint_left.mp (hd k hk) (a hx) (b (eq ▸ hx))

theorem Rows.pin (h : Rows A s P Q) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Rows A s (fun i => P i \ X) (fun i => Q i \ Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi),← sdiff_union_of_subset (hx j hj),p])
    (by rw [← sdiff_union_of_subset (hy i hi),← sdiff_union_of_subset (hy j hj),q])

theorem Cell.pin_two [NeZero N] (h : Cell A s P Q n)
    (sub : t ⊆ s) (hx : ∀ i ∈ t, X ⊆ P i) (hy : ∀ i ∈ t, Y ⊆ Q i)
    (two : X.card + Y.card = 2)
    (big : ∀ i ∈ t, 4 ≤ (P i).card + (Q i).card)
    (rank : ∀ i ∈ t, (P i \ X).card = 1 → (Q i \ Y).card = 1 → 4 ≤ n i) :
    total t P Q ≤ 3/32 := by
  have pinned := (h.toRows.mono sub).pin hx hy
  have cross := (h.cross.mono sub).pin (fun i hi => h.disj i (sub hi)) hx hy
  obtain ⟨z,f⟩ := h.full
  have disp' (i : ι) (hi : i ∈ t) (p : (P i \ X).card = 1) (q : (Q i \ Y).card = 1) :
      disp (P i \ X) (Q i \ Y) = z - disp X Y := by
    have := rank i hi p q
    have := h.lower i (sub hi)
    rw [card_sdiff_of_subset (hx i hi)] at p
    rw [card_sdiff_of_subset (hy i hi)] at q
    rw [disp_strip (hx i hi) (hy i hi),f _ (sub hi) (by omega)]
  have bound := cross.support_two pinned.disj (by
    intro i hi
    have := big i hi
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi)]
    omega) (no_opposite_of_unique (by
      intro i hi j hj p q r u
      exact pinned.unique_small h.board hi hj p q r u
        ((disp' i hi p q).trans (disp' j hj r u).symm)))
  unfold total at *
  rw [sum_mass_strip hx hy,show mass X.card Y.card = 1/4 by norm_num [mass,two]]
  linarith

theorem Cell.C_A (h : Cell A s P Q n) (c : HasC s P Q)
    (fixed : Fixed A (marksA s P Q n) P Q z) : (marksA s P Q n).card ≤ 1 := by
  obtain ⟨i,hi,p,q⟩ := c
  have ne (j : ι) (hj : j ∈ marksA s P Q n) : j ≠ i := by
    rintro rfl
    have := (mem_A.mp hj).2.1
    omega
  have x (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.forced (mem_A.mp hj).1 hi (ne j hj) q
  have y (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.symm.forced (mem_A.mp hj).1 hi (ne j hj) p
  apply (fixed.strip x y).singleton_bound h.board
  · intro j hj
    rw [card_sdiff_of_subset (x j hj),(mem_A.mp hj).2.1,q]
  · intro j hj
    rw [card_sdiff_of_subset (y j hj),(mem_A.mp hj).2.2.1,p]

theorem Cell.C_B (h : Cell A s P Q n) (c : HasC s P Q)
    (b : (marksB s P Q).Nonempty) : (marksB s P Q).card = 1 ∧ (marksA s P Q n).card = 0 := by
  obtain ⟨i,hi,p,q⟩ := c
  obtain ⟨j,hj⟩ := b
  obtain ⟨sj,e⟩ := mem_B.mp hj
  have ne : i ≠ j := by rintro rfl; omega
  have only2 : ∀ k ∈ s, k = i ∨ k = j := by
    rcases (h.B_size hj).2 with ⟨_,u⟩ | ⟨u,_⟩
    · exact h.cross.symm.closed (fun k hk => (h.disj k hk).symm) hi sj ne p u
    · exact h.cross.closed h.disj hi sj ne q u
  constructor
  · apply card_eq_one.mpr
    refine ⟨j,eq_singleton_iff_unique_mem.mpr ⟨hj,?_⟩⟩
    intro k hk
    obtain ⟨sk,bk⟩ := mem_B.mp hk
    rcases only2 k sk with rfl | rfl <;> first | rfl | omega
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,pk,qk,_⟩ := mem_A.mp hk
    rcases only2 k sk with rfl | rfl <;> omega

theorem Cell.C_only [NeZero N] (h : Cell A s P Q n) (c : HasC s P Q)
    (a : (marksA s P Q n).card = 0) (b : (marksB s P Q).card = 0) : score s P Q ≤ 2 := by
  classical
  obtain ⟨i,hi,p,q⟩ := c
  have sub := erase_subset i s
  have x (j : ι) (hj : j ∈ s.erase i) := h.cross.forced (sub hj) hi (mem_erase.mp hj).1 q
  have y (j : ι) (hj : j ∈ s.erase i) := h.cross.symm.forced (sub hj) hi (mem_erase.mp hj).1 p
  have four (j : ι) (hj : j ∈ s.erase i) : 4 ≤ n j := by
    have sj := sub hj
    have := h.rank j sj
    have := h.lp j sj
    have := h.lq j sj
    have := card_le_card (x j hj)
    have := card_le_card (y j hj)
    have na : j ∉ marksA s P Q n := by simp [card_eq_zero.mp a]
    have nb : j ∉ marksB s P Q := by simp [card_eq_zero.mp b]
    rw [mem_A] at na
    rw [mem_B] at nb
    simp only [sj,true_and] at na nb
    have nc : ¬ ((P j).card = 1 ∧ (Q j).card = 1) :=
      fun r => (mem_erase.mp hj).1 (h.unique_C sj hi r.1 r.2 p q)
    omega
  have bound := h.pin_two sub x y (by omega)
    (by intro j hj; have := h.lower j (sub hj); have := four j hj; omega)
    (fun j hj _ _ => four j hj)
  unfold score total at *
  rw [← add_sum_erase s _ hi,p,q,show mass 1 1 = 1/4 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Orientation
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}

structure Oriented (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  one : ∀ i ∈ marksB s P Q, (Q i).card = 1

def labelsB (s : Finset ι) (P Q : ι → Finset (ZMod N)) : Finset (ZMod N) :=
  (marksB s P Q).biUnion Q

theorem Oriented.two (h : Oriented A s P Q n) (hi : i ∈ marksB s P Q) : (P i).card = 2 := by
  have := h.one i hi
  have := (mem_B.mp hi).2
  omega

theorem Oriented.separate (h : Oriented A s P Q n)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) : Disjoint (Q i) (Q j) :=
  (h.disj j (mem_B.mp hj).1).mono_left (h.cross.forced (mem_B.mp hj).1
    (mem_B.mp hi).1 ne.symm (h.one i hi))

theorem Oriented.card (h : Oriented A s P Q n) : (labelsB s P Q).card = (marksB s P Q).card := by
  have d : ((marksB s P Q) : Set ι).PairwiseDisjoint Q :=
    fun _ hi _ hj ne => h.separate hi hj ne
  rw [labelsB,card_biUnion d,sum_congr rfl h.one]
  simp

theorem Oriented.join (h : Oriented A s P Q n) (hi : i ∈ s) :
    labelsB s P Q ⊆ P i ∪ Q i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  by_cases eq : i = j
  · subst j; exact mem_union_right _ hx
  · exact mem_union_left _ (h.cross.forced hi (mem_B.mp hj).1 eq (h.one j hj) hx)

theorem Oriented.pin (h : Oriented A s P Q n) (hi : i ∈ s) (no : i ∉ marksB s P Q) :
    labelsB s P Q ⊆ P i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact h.cross.forced hi (mem_B.mp hj).1 (fun e => no (e.symm ▸ hj)) (h.one j hj) hx

theorem Oriented.count (h : Oriented A s P Q n) : (marksB s P Q).card ≤ 3 := by
  by_cases empty : marksB s P Q = ∅
  · simp [empty]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  have a := (mem_B.mp hi).1
  have bound := card_le_card (h.join a)
  rwa [h.card,card_union_of_disjoint (h.disj _ a),(mem_B.mp hi).2] at bound

theorem Oriented.full_three (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) : labelsB s P Q = P i ∪ Q i := by
  apply eq_of_subset_of_card_le (h.join (mem_B.mp hi).1)
  rw [card_union_of_disjoint (h.disj _ (mem_B.mp hi).1),h.card,three,(mem_B.mp hi).2]

theorem Oriented.no_common (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    {x : ZMod N} (common : ∀ i ∈ marksB s P Q, x ∈ P i) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (marksB s P Q).card by omega)
  have xw : x ∈ labelsB s P Q := by
    rw [h.full_three three hi]
    exact mem_union_left _ (common i hi)
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp xw
  exact disjoint_left.mp (h.disj j (mem_B.mp hj).1) (common j hj) xj

theorem Oriented.different (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  intro eq
  have whole : (∑ x ∈ P i, x) + (∑ x ∈ Q i, x) = (∑ x ∈ P j, x) + ∑ x ∈ Q j, x := by
    rw [← sum_union (h.disj _ (mem_B.mp hi).1),← sum_union (h.disj _ (mem_B.mp hj).1),
      ← h.full_three three hi,← h.full_three three hj]
  obtain ⟨x,hx⟩ := card_eq_one.mp (h.one _ hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (h.one _ hj)
  have xi : x ∈ Q i := by simp [hx]
  have yj : y ∈ Q j := by simp [hy]
  simp only [disp,val_sum_id,hx,hy,sum_singleton] at eq whole
  have xy := h.board.double _ (h.neg i (mem_B.mp hi).1 xi) _ (h.neg j (mem_B.mp hj).1 yj)
    (by linear_combination whole - eq)
  exact disjoint_left.mp (h.separate hi hj ne) xi (xy.symm ▸ yj)

theorem Oriented.A_fixed (h : Oriented A s P Q n) (hi : i ∈ marksA s P Q n) :
    labelsB s P Q ⊆ P i := by
  obtain ⟨si,p,q,_⟩ := mem_A.mp hi
  exact h.pin si (by simp [mem_B,p,q])

theorem Oriented.no_A (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3) :
    (marksA s P Q n).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  have le := card_le_card (h.A_fixed hi)
  rw [h.card,three,(mem_A.mp hi).2.1] at le
  omega

theorem Oriented.A_le (h : Oriented A s P Q n) (two : (marksB s P Q).card = 2) :
    (marksA s P Q n).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra no
  have eq (k : ι) (hk : k ∈ marksA s P Q n) : labelsB s P Q = P k :=
    eq_of_subset_of_card_le (h.A_fixed hk) (by rw [h.card,two,(mem_A.mp hk).2.1])
  have si := (mem_A.mp hi).1
  have sj := (mem_A.mp hj).1
  obtain ⟨x,hx,hy⟩ := h.cross i si j sj no
  rw [← eq i hi,eq j hj] at hx
  exact disjoint_left.mp (h.disj _ sj) hx hy

end
end Research.Modulus.SignedRows
end

section -- FormalRows.CellB
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}

theorem mass_B (hi : i ∈ marksB s P Q) : mass (P i).card (Q i).card = 1/8 := by
  norm_num [mass,(mem_B.mp hi).2]

theorem total_B (s : Finset ι) (P Q : ι → Finset (ZMod N)) :
    total (marksB s P Q) P Q = (marksB s P Q).card / 8 := by
  unfold total
  rw [sum_congr rfl (fun _ hi => mass_B hi),sum_const,nsmul_eq_mul]
  ring

theorem Cell.orientation (h : Cell A s P Q n) :
    Oriented A s P Q n ∨ Oriented A s Q P n ∨
      ((marksB s P Q).card = 2 ∧ (marksA s P Q n).card = 0 ∧ score s P Q = -4) := by
  classical
  by_cases a : ∀ i ∈ marksB s P Q, (Q i).card = 1
  · exact Or.inl ⟨h,a⟩
  by_cases b : ∀ i ∈ marksB s P Q, (P i).card = 1
  · exact Or.inr (Or.inl ⟨h.symm,by rw [marksB_symm]; exact b⟩)
  push Not at a b
  obtain ⟨j,hj,bigj⟩ := a
  obtain ⟨i,hi,bigi⟩ := b
  have pi := (h.B_size hi).2
  have pj := (h.B_size hj).2
  have qi : (Q i).card = 1 := by omega
  have qj : (P j).card = 1 := by omega
  have ne : i ≠ j := by rintro rfl; omega
  have si := (mem_B.mp hi).1
  have sj := (mem_B.mp hj).1
  have all := h.cross.closed h.disj si sj ne qi qj
  have pair : s = {i,j} := by
    apply Subset.antisymm
    · intro k hk
      simpa only [mem_insert,mem_singleton] using all k hk
    · exact insert_subset si (singleton_subset_iff.mpr sj)
  have every : marksB s P Q = s := by
    apply Subset.antisymm (filter_subset _ _)
    intro k hk
    rcases all k hk with rfl | rfl <;> assumption
  have count : (marksB s P Q).card = 2 := by rw [every,pair,card_pair ne]
  refine Or.inr (Or.inr ⟨count,?_,?_⟩)
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,p,q,_⟩ := mem_A.mp hk
    have := (mem_B.mp (show k ∈ marksB s P Q by rw [every]; exact sk)).2
    omega
  · have eq := total_B s P Q
    rw [count,every] at eq
    norm_num [score,eq]

theorem Cell.B_count (h : Cell A s P Q n) : (marksB s P Q).card ≤ 3 := by
  rcases h.orientation with oriented | oriented | ⟨c,_,_⟩
  · exact oriented.count
  · rw [← marksB_symm]; exact oriented.count
  · omega

theorem Oriented.score_B [NeZero N] (h : Oriented A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) : score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 := by
  classical
  let t := s \ marksB s P Q
  have sub : t ⊆ s := sdiff_subset
  have split : total s P Q = total t P Q + (marksB s P Q).card / 8 := by
    rw [← total_B]
    exact (sum_sdiff (show marksB s P Q ⊆ s from filter_subset _ _)).symm
  have pin (k : ι) (hk : k ∈ t) := h.pin (sub hk) (mem_sdiff.mp hk).2
  have big (k : ι) (hk : k ∈ t) : 4 ≤ (P k).card + (Q k).card := by
    obtain ⟨j,hj⟩ := someB
    have sk := sub hk
    have sj := (mem_B.mp hj).1
    have ne : k ≠ j := fun eq => (mem_sdiff.mp hk).2 (eq.symm ▸ hj)
    obtain ⟨x,hx,_⟩ := h.cross k sk j sj ne
    obtain ⟨y,hy,_⟩ := h.cross.symm k sk j sj ne
    have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
    have := card_pos.mpr (show (Q k).Nonempty from ⟨y,hy⟩)
    have nb : (P k).card + (Q k).card ≠ 3 := fun e => (mem_sdiff.mp hk).2 (mem_B.mpr ⟨sk,e⟩)
    have nc : ¬ ((P k).card = 1 ∧ (Q k).card = 1) := fun e => no ⟨k,sk,e⟩
    omega
  have c := h.count
  have pos := card_pos.mpr someB
  rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
      (marksB s P Q).card = 3 by omega with one | two | three
  · have rows := h.toRows.mono sub
    have cross := (h.cross.mono sub).pin_pos rows.disj pin
    have b := cross.support_three (fun k hk => (rows.disj k hk).mono_left sdiff_subset) (by
      intro k hk
      have := big k hk
      rw [card_sdiff_of_subset (pin k hk),h.card,one]
      omega)
    have bt : total t P Q ≤ 3/16 := by
      unfold total at *
      rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),h.card,one]
      simp only [card_empty,sdiff_empty]
      rw [show mass 1 0 = 1/2 by norm_num [mass]]
      linarith
    rw [score,split,one]
    push_cast
    linarith
  · have bt := h.pin_two sub pin (Y:=∅) (fun _ _ => empty_subset _)
      (by rw [h.card,two,card_empty]) big (by
        intro k hk p _
        rw [card_sdiff_of_subset (pin k hk),h.card,two] at p
        have := h.lp k (sub hk)
        omega)
    rw [score,split,two]
    push_cast
    linarith
  · rw [three]
    push_cast
    linarith [h.basic]

theorem Cell.with_B [NeZero N] (h : Cell A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) :
    score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 ∧
    ((marksB s P Q).card = 2 → (marksA s P Q n).card ≤ 1) := by
  rcases h.orientation with a | b | ⟨two,zero,neg⟩
  · exact ⟨a.score_B no someB,a.A_le⟩
  · rw [← score_symm,← marksB_symm,← marksA_symm]
    rw [← marksB_symm] at someB
    exact ⟨b.score_B (by rw [hasC_symm]; exact no) someB,b.A_le⟩
  · norm_num [two,zero,neg]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Local
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

structure Corner (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 3
  basic : w + a + t ≤ 5 + ind (a = 3)
  spare : a = 0 → (¬c ∨ t ≠ 1) → w + a + t ≤ 4

structure Center (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 6
  basic : w + t ≤ 4 + ind (c ∧ t = 1)
  zero : c → t = 1 → a = 0

structure Edge (w : ℚ) (u a b : ℕ) (c d c₀ : Prop) : Prop where
  count : u ≤ 3
  basic : w ≤ (min a b : ℕ) + (u : ℚ) + ind (u = 3) - ind (u = 1)
  forced : u = 3 → a = 0 ∧ b = 0 ∧ ¬c ∧ ¬d ∧ ¬c₀

theorem Edge.symm {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀) :
    Edge w u b a d c c₀ where
  count := h.count
  basic := by rw [min_comm]; exact h.basic
  forced hu := by obtain ⟨r,t,f,g,k⟩ := h.forced hu; exact ⟨t,r,g,f,k⟩

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

structure Balanced (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  positive : ∀ i ∈ s, 1 ≤ (P i).card
  negative : ∀ i ∈ s, 1 ≤ (Q i).card
  top : (marksB s P Q).card ≤ 2

theorem Balanced.large (h : Balanced A s P Q n) (no : ¬ HasC s P Q)
    (b : (marksB s P Q).card = 0) : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card := by
  intro i hi
  have := h.positive i hi
  have := h.negative i hi
  have nc : ¬ ((P i).card = 1 ∧ (Q i).card = 1) := fun c => no ⟨i,hi,c⟩
  have nb : (P i).card + (Q i).card ≠ 3 := by
    intro eq
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,eq⟩⟩)
    omega
  omega

theorem Balanced.corner [NeZero N] (h : Balanced A s P Q n)
    (fixed : Fixed A (marksA s P Q n) P Q z) :
    Corner (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  have a := h.A_count fixed
  have b := h.top
  have w := h.basic
  have extra := ind_nonneg ((marksA s P Q n).card = 3)
  refine ⟨a,?basic,?spare⟩
  case basic =>
    by_cases c : HasC s P Q
    · by_cases pos : (marksB s P Q).Nonempty
      · obtain ⟨one,zero⟩ := h.C_B c pos
        rw [one,zero]
        norm_num [ind]
        linarith
      · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
        have few : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast h.C_A c fixed
        rw [zero,Nat.cast_zero]
        linarith
    by_cases pos : (marksB s P Q).Nonempty
    · obtain ⟨wb,few⟩ := h.with_B c pos
      have := card_pos.mpr pos
      rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 by omega with one | two
      · rw [one,Nat.cast_one] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 3 := by exact_mod_cast a
        linarith
      · rw [two,Nat.cast_ofNat] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast few two
        linarith
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c zero)
    rw [zero,Nat.cast_zero]
    by_cases three : (marksA s P Q n).card = 3
    · rw [ind_true three,three,Nat.cast_ofNat]
      rw [three,Nat.cast_ofNat] at wb
      linarith
    · have : ((marksA s P Q n).card : ℚ) ≤ 2 := by exact_mod_cast (show (marksA s P Q n).card ≤ 2 by omega)
      linarith
  case spare =>
    intro zero guard
    rw [zero,Nat.cast_zero,add_zero]
    by_cases c : HasC s P Q
    · have none : ¬ (marksB s P Q).Nonempty := fun pos =>
        guard.resolve_left (not_not.mpr c) (h.C_B c pos).1
      have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp none)
      rw [b0,Nat.cast_zero]
      linarith [h.C_only c zero b0]
    by_cases pos : (marksB s P Q).Nonempty
    · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast b
      linarith [(h.with_B c pos).1]
    have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c b0)
    rw [zero,Nat.cast_zero] at wb
    rw [b0,Nat.cast_zero]
    linarith

theorem Balanced.center [NeZero N] (h : Balanced A s P Q n) :
    Center (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  refine ⟨h.A_cost,?_,?_⟩
  · have w := h.basic
    by_cases pos : (marksB s P Q).Nonempty
    · by_cases c : HasC s P Q
      · have one := (h.C_B c pos).1
        rw [ind_true ⟨c,one⟩,one,Nat.cast_one]
        linarith
      · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast h.top
        rw [ind_false (fun p => c p.1)]
        linarith [(h.with_B c pos).1]
    · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
      rw [zero,Nat.cast_zero]
      linarith [ind_nonneg (HasC s P Q ∧ (0:ℕ) = 1)]
  · intro c one
    exact (h.C_B c (card_pos.mp (by omega))).2

theorem Cell.edge_marked [NeZero N] (h : Cell A s P Q n)
    (pos : ∀ i ∈ s, 2 ≤ (P i).card) (none : (marksB s P Q).card = 0)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  by_cases big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card
  · exact h.score_marked big fixed sub
  push Not at big
  obtain ⟨i,hi,lt⟩ := big
  have nb : (P i).card + (Q i).card ≠ 3 := fun e => by
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,e⟩⟩)
    omega
  have := pos i hi
  have p : (P i).card = 2 := by omega
  have q : (Q i).card = 0 := by omega
  have w : score s P Q = -4 := by
    have eq := h.cross.symm.alone hi (card_eq_zero.mp q)
    rw [score,eq]
    norm_num [total,p,q,mass]
  have count : (t.card : ℚ) ≤ (small22 s P Q).card := by exact_mod_cast card_le_card sub
  linarith

theorem Cell.edge_bound [NeZero N] (h : Cell A s P Q n)
    (no : ¬ HasC s P Q) {a b : ℕ}
    (empty : (marksB s P Q).card = 0 → score s P Q ≤ a ∧ score s P Q ≤ b) :
    score s P Q ≤ (min a b : ℕ) + ((marksB s P Q).card : ℚ) +
      ind ((marksB s P Q).card = 3) - ind ((marksB s P Q).card = 1) := by
  by_cases pos : (marksB s P Q).Nonempty
  · have w := (h.with_B no pos).1
    have := card_pos.mpr pos
    have := h.B_count
    have nn : (0:ℚ) ≤ (min a b : ℕ) := by positivity
    rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
        (marksB s P Q).card = 3 by omega with e | e | e
    · rw [e,Nat.cast_one] at w ⊢
      rw [ind_false (by decide : (1:ℕ) ≠ 3),ind_true rfl]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_false (by decide : (2:ℕ) ≠ 3),ind_false (by decide : (2:ℕ) ≠ 1)]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_true rfl,ind_false (by decide : (3:ℕ) ≠ 1)]
      linarith
  · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have pair := empty zero
    rw [zero]
    simpa [ind] using le_min pair.1 pair.2

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Face
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

def aSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ) (C T : Finset (ZMod N)) :=
  marksA (chosen s P Q C T) (trim C P) (trim C Q) n

def bSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) :=
  marksB (chosen s P Q C T) (trim C P) (trim C Q)

def siteC (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : Prop :=
  HasC (chosen s P Q C T) (trim C P) (trim C Q)

theorem aSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ)
    (sub : T ⊆ C) : aSet s Q P n C (C \ T) = aSet s P Q n C T := by
  rw [aSet,aSet,chosen_symm _ _ _ sub,marksA_symm]

theorem bSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : bSet s Q P C (C \ T) = bSet s P Q C T := by
  rw [bSet,bSet,chosen_symm _ _ _ sub,marksB_symm]

theorem siteC_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteC s Q P C (C \ T) ↔ siteC s P Q C T := by
  rw [siteC,siteC,chosen_symm _ _ _ sub,hasC_symm]

theorem siteW_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteW s Q P C (C \ T) = siteW s P Q C T := by
  rw [siteW,siteW,chosen_symm _ _ _ sub,score_symm]

theorem Face.size (h : Face A s P Q z n C a b c d) : C.card = 4 := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h.letters
  simp [h.core,ab,ac,ad,bc,bd,cd]

theorem Face.rev (h : Face A s P Q z n C a b c d) : Face A s Q P (-z) n C c d a b := by
  refine ⟨h.toHigh.symm,?_,?_,h.meets.symm,fun i hi => (h.original i hi).trans (h.bal i hi)⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core]
    ext x
    simp only [mem_insert,mem_singleton]
    tauto

theorem Face.swapP (h : Face A s P Q z n C a b c d) : Face A s P Q z n C b a c d := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,insert_comm]
  · rw [pair_comm]; exact h.meets

theorem Face.swapQ (h : Face A s P Q z n C a b c d) : Face A s P Q z n C a b d c := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,pair_comm c d]
  · rw [pair_comm d c]; exact h.meets

theorem Face.member (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    c ∈ P i ∩ C ∨ d ∈ P i ∩ C := by
  obtain ⟨x,hx,xp⟩ := not_disjoint_iff.mp (h.meets i hi).2
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [h.core,xp]

theorem Face.use (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    1 ≤ (P i ∩ C).card := card_pos.mpr (by
  rcases h.member hi with e | e <;> exact ⟨_,e⟩)

theorem Face.split (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    (trim C P i).card + (P i ∩ C).card = n i := by
  rw [h.original i hi,trim_card]

theorem Face.capacity (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C T) :
    n i ≤ (trim C P i).card + T.card := by
  have := h.split (chosen_subset hi)
  have := card_le_card (mem_chosen.mp hi).2.1
  omega

theorem Face.cell (h : Face A s P Q z n C a b c d) (sub : T ⊆ C) :
    Cell A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toRows := h.rows C T
  board := h.board
  cross := h.cross.chosen C T
  rank i hi := by rw [h.original i (chosen_subset hi)]; exact h.big _ (chosen_subset hi)
  lp i hi := by
    have := h.split (chosen_subset hi)
    have := h.use (chosen_subset hi)
    omega
  lq i hi := by
    have := h.rev.split (chosen_subset hi)
    have := h.rev.use (chosen_subset hi)
    omega
  lower i hi := by
    have := h.split (chosen_subset hi)
    have := h.rev.split (chosen_subset hi)
    have := (mem_chosen.mp hi).2.size sub
    have := h.size
    omega
  full := by
    refine ⟨z - disp T (C \ T),?_⟩
    intro i hi eq
    obtain ⟨p,q⟩ := h.fill sub hi (by
      have := h.size
      have := h.original i (chosen_subset hi)
      have := h.bal i (chosen_subset hi)
      omega)
    rw [h.residual C (chosen_subset hi),p,q]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.BalancedFace
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem Face.oriented_count (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2)
    (o : Oriented A (chosen s P Q C T) (trim C P) (trim C Q) n) :
    (bSet s P Q C T).card ≤ 2 := by
  by_contra! no
  have bound : (bSet s P Q C T).card ≤ 3 := o.count
  have three : (bSet s P Q C T).card = 3 := by omega
  have shape (k : ι) (hk : k ∈ bSet s P Q C T) :
      P k ∩ C ∈ T.powersetCard 1 ∧ Q k ∩ C = C \ T := by
    have ck := (mem_B.mp hk).1
    have sk := chosen_subset ck
    have m := (mem_chosen.mp ck).2
    have := h.split sk
    have := h.rev.split sk
    have := o.one _ hk
    have := o.two hk
    have := (o.B_size hk).1
    have := card_sdiff_of_subset sub
    have := h.size
    exact ⟨mem_powersetCard.mpr ⟨m.1,by omega⟩,eq_of_subset_of_card_le m.negative (by omega)⟩
  have small : (bSet s P Q C T).card ≤ (T.powersetCard 1).card := by
    apply card_le_card_of_injOn (fun i => P i ∩ C)
    · exact fun _ hi => (shape _ hi).1
    · intro i hi j hj eq
      by_contra ne
      apply o.different three hi hj ne
      exact h.same_residual (chosen_subset (mem_B.mp hi).1) (chosen_subset (mem_B.mp hj).1)
        eq ((shape _ hi).2.trans (shape _ hj).2.symm)
  simp [size] at small
  omega

theorem Face.balanced (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2) :
    Balanced A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toCell := h.cell sub
  positive i hi := by
    have := h.capacity hi
    have := (h.cell sub).rank i hi
    omega
  negative i hi := by
    have := h.rev.capacity (T:=C \ T) (i:=i) (by rw [chosen_symm _ _ _ sub]; exact hi)
    have := (h.cell sub).rank i hi
    have := card_sdiff_of_subset sub
    have := h.size
    omega
  top := by
    rcases (h.cell sub).orientation with f | f | ⟨e,_,_⟩
    · exact h.oriented_count sub size f
    · change (bSet s P Q C T).card ≤ 2
      rw [← bSet_rev s P Q sub]
      apply h.rev.oriented_count sdiff_subset (by rw [card_sdiff_of_subset sub,h.size,size])
      rw [chosen_symm _ _ _ sub]
      exact f
    · exact e.le

theorem Face.center [NeZero N] (h : Face A s P Q z n C a b c d) :
    Center (siteW s P Q C {c,d}) (aSet s P Q n C {c,d}).card (bSet s P Q C {c,d}).card
      (siteC s P Q C {c,d}) :=
  (h.balanced (T:={c,d}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.2.2.2.2)).center

end
end Research.Modulus.SignedRows
end

section -- FormalRows.IncidenceA
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem mem_aSet : i ∈ aSet s P Q n C T ↔
    i ∈ marksA s (trim C P) (trim C Q) n ∧ Matches C T (P i) (Q i) := by
  simp only [aSet,mem_A,mem_chosen]
  tauto

theorem mem_bSet : i ∈ bSet s P Q C T ↔
    i ∈ marksB s (trim C P) (trim C Q) ∧ Matches C T (P i) (Q i) := by
  simp only [bSet,mem_B,mem_chosen]
  tauto

theorem matches_core {L R : Finset (ZMod N)} (sub : T ⊆ C) :
    Matches C T L R ↔ L ∩ C ⊆ T ∧ R ∩ C ⊆ C \ T := by
  refine ⟨fun h => ⟨h.1,h.negative⟩,fun h => ⟨h.1,disjoint_left.mpr ?_⟩⟩
  intro x hx xt
  exact (mem_sdiff.mp (h.2 (mem_inter.mpr ⟨hx,sub xt⟩))).2 xt

theorem Face.singleton_core (h : Face A s P Q z n C a b c d) (hi : i ∈ s)
    (p : (trim C P i).card = 2) (rank : n i = 3) :
    ∃ x, (x = c ∨ x = d) ∧ P i ∩ C = {x} := by
  have := h.split hi
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (P i ∩ C).card = 1 by omega)
  have := h.member hi
  rw [hx,mem_singleton,mem_singleton] at this
  exact ⟨x,by grind only,hx⟩

theorem Face.a_pattern (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksA s (trim C P) (trim C Q) n) :
    ∃ x y, (x = c ∨ x = d) ∧ (y = a ∨ y = b) ∧ P i ∩ C = {x} ∧ Q i ∩ C = {y} ∧
      ∀ T ⊆ C, i ∈ aSet s P Q n C T ↔ x ∈ T ∧ y ∉ T := by
  obtain ⟨si,p,q,r⟩ := mem_A.mp hi
  obtain ⟨x,hx,px⟩ := h.singleton_core si p r
  obtain ⟨y,hy,qy⟩ := h.rev.singleton_core si q r
  refine ⟨x,y,hx,hy,px,qy,?_⟩
  intro T sub
  have yc : y ∈ C := (mem_inter.mp (show y ∈ Q i ∩ C by rw [qy]; simp)).2
  simp only [mem_aSet,hi,true_and,matches_core sub,px,qy,singleton_subset_iff,mem_sdiff,yc]

theorem Face.fixed_A (h : Face A s P Q z n C a b c d) :
    Fixed A (aSet s P Q n C {a,c}) (trim C P) (trim C Q) (z - disp {c} {b}) := by
  have sub : aSet s P Q n C {a,c} ⊆ s := fun _ hi => (mem_A.mp (mem_aSet.mp hi).1).1
  have both (k : ι) (hk : k ∈ aSet s P Q n C {a,c}) : P k ∩ C = {c} ∧ Q k ∩ C = {b} := by
    obtain ⟨x,y,xs,ys,px,qy,pattern⟩ := h.a_pattern (mem_aSet.mp hk).1
    have mem := (pattern {a,c} (by simp [h.core,insert_subset_iff,singleton_subset_iff])).mp hk
    have diff := h.letters
    simp only [Four,mem_insert,mem_singleton] at diff mem
    grind only
  exact (h.toFixed.mono sub).trim_of_common (fun k hk => (both k hk).1) (fun k hk => (both k hk).2)

theorem Face.corner [NeZero N] (h : Face A s P Q z n C a b c d) :
    Corner (siteW s P Q C {a,c}) (aSet s P Q n C {a,c}).card (bSet s P Q C {a,c}).card
      (siteC s P Q C {a,c}) :=
  (h.balanced (T:={a,c}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.1)).corner h.fixed_A

theorem Face.edge_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c} = aSet s P Q n C {a,c} ∪ aSet s P Q n C {b,c} ∧
    Disjoint (aSet s P Q n C {a,c}) (aSet s P Q n C {b,c}) := by
  have sa : ({a,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sb : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sa,pattern _ sb,pattern _ sc,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,ys,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sa] at hi
    rw [pattern _ sb] at hj
    simp only [mem_insert,mem_singleton] at hi hj
    grind only

theorem Face.center_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c,d} = aSet s P Q n C {c} ∪ aSet s P Q n C {d} ∧
    Disjoint (aSet s P Q n C {c}) (aSet s P Q n C {d}) := by
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have sd : ({d} : Finset _) ⊆ C := by simp [h.core]
  have ss : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sc,pattern _ sd,pattern _ ss,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,_,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sc] at hi
    rw [pattern _ sd] at hj
    simp only [mem_singleton] at hi hj
    grind only

theorem Face.sum_A (h : Face A s P Q z n C a b c d) :
    (aSet s P Q n C {c,d}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card +
      (aSet s P Q n C {b,d}).card + (aSet s P Q n C {a,d}).card := by
  classical
  rw [h.center_A.1,card_union_of_disjoint h.center_A.2,
    h.edge_A.1,card_union_of_disjoint h.edge_A.2,
    h.swapQ.swapP.edge_A.1,card_union_of_disjoint h.swapQ.swapP.edge_A.2]
  omega

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Edges
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem Face.positive_edge (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C {c}) : 2 ≤ (trim C P i).card := by
  have cap := h.capacity hi
  rw [card_singleton] at cap
  have := h.big i (chosen_subset hi)
  have := h.original i (chosen_subset hi)
  omega

theorem Face.edge_oriented (h : Face A s P Q z n C a b c d) :
    Oriented A (chosen s P Q C {c}) (trim C P) (trim C Q) n := by
  have cell := h.cell (T:={c}) (by simp [h.core])
  refine ⟨cell,?_⟩
  intro i hi
  have := (cell.B_size hi).2
  have := h.positive_edge (mem_B.mp hi).1
  omega

theorem Face.edge_22 (h : Face A s P Q z n C a b c d) :
    small22 (chosen s P Q C {c}) (trim C P) (trim C Q) = aSet s P Q n C {c} := by
  ext i
  simp only [aSet,marksA,small22,mem_filter]
  constructor
  · intro hi
    have cap := h.capacity hi.1
    rw [card_singleton] at cap
    have := h.big i (chosen_subset hi.1)
    have := h.original i (chosen_subset hi.1)
    exact ⟨hi,by omega⟩
  · exact And.left

theorem Face.edge_not_C (h : Face A s P Q z n C a b c d)
    (three : (bSet s P Q C {c}).card = 3) (mem : c ∈ T) : ¬ siteC s P Q C T := by
  rintro ⟨j,hj,p,q⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp q
  apply h.edge_oriented.no_common three (x:=x)
  intro i hi
  have ci := (mem_B.mp hi).1
  have ne : i ≠ j := by
    rintro rfl
    have := h.positive_edge ci
    omega
  obtain ⟨y,hy,yj⟩ := h.cross.comparable (singleton_subset_iff.mpr mem) ci hj ne
  exact (show y = x by simpa [hx] using yj) ▸ hy

theorem Face.edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {c}) (bSet s P Q C {c}).card
      (aSet s P Q n C {a,c}).card (aSet s P Q n C {b,c}).card
      (siteC s P Q C {a,c}) (siteC s P Q C {b,c}) (siteC s P Q C {c,d}) := by
  classical
  have o := h.edge_oriented
  have no : ¬ siteC s P Q C {c} := by
    rintro ⟨i,hi,p,_⟩
    have := h.positive_edge hi
    omega
  have eq := h.edge_A.1
  have dj := h.edge_A.2
  have count : (aSet s P Q n C {c}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card := by
    rw [eq,card_union_of_disjoint dj]
  refine ⟨o.count,o.edge_bound no ?_,?_⟩
  · intro zero
    have lhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_left)
    have rhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.swapP.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_right)
    rw [h.edge_22,count,Nat.cast_add] at lhs rhs
    exact ⟨by linarith,by linarith⟩
  · intro three
    have zero : (aSet s P Q n C {c}).card = 0 := o.no_A three
    refine ⟨by omega,by omega,h.edge_not_C three (by simp),
      h.edge_not_C three (by simp),h.edge_not_C three (by simp)⟩

theorem Face.upper_edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {b,c,d}) (bSet s P Q C {b,c,d}).card
      (aSet s P Q n C {b,c}).card (aSet s P Q n C {b,d}).card
      (siteC s P Q C {b,c}) (siteC s P Q C {b,d}) (siteC s P Q C {c,d}) := by
  have edge := h.rev.edge.symm
  have e : ({b,c,d} : Finset _) ⊆ C := by simp [h.core]
  have x : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have y : ({b,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have r : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  have ee : C \ {b,c,d} = {a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have xx : C \ {b,c} = {d,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have yy : C \ {b,d} = {c,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have rr : C \ {c,d} = {a,b} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  rw [← siteW_rev _ _ _ e,← bSet_rev _ _ _ e,← aSet_rev _ _ _ _ x,← aSet_rev _ _ _ _ y,
    ← siteC_rev _ _ _ x,← siteC_rev _ _ _ y,← siteC_rev _ _ _ r,ee,xx,yy,rr]
  exact edge

end
end Research.Modulus.SignedRows
end

section -- FormalRows.IncidenceB
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

def Bpart (a b c d : ZMod N) (L R : Finset (ZMod N)) : Prop :=
  (L = {c} ∧ (R = {a,b} ∨ R = {a,d} ∨ R = {b,d})) ∨
  (L = {d} ∧ (R = {a,b} ∨ R = {a,c} ∨ R = {b,c}))

def matchValue (L R T : Finset (ZMod N)) : ℚ := ind (L ⊆ T ∧ Disjoint R T)

theorem Face.Bpart (h : Face A s P Q z n C a b c d) (hi : i ∈ s) (rank : n i = 3)
    (p : (trim C P i).card = 2) (q : (trim C Q i).card = 1) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) := by
  obtain ⟨x,hx,px⟩ := h.singleton_core hi p rank
  have := h.rev.split hi
  obtain ⟨y,w,yw,qy⟩ := card_eq_two.mp (show (Q i ∩ C).card = 2 by omega)
  have ys : ({y,w} : Finset _) ⊆ C := by rw [← qy]; exact inter_subset_right
  have dj : Disjoint (P i ∩ C) (Q i ∩ C) := (h.disj i hi).mono inter_subset_left inter_subset_left
  rw [px,qy] at dj ⊢
  rw [h.core] at ys
  simp only [insert_subset_iff,singleton_subset_iff,disjoint_singleton_left,mem_insert,
    mem_singleton,SignedRows.Bpart,pair_eq_or,singleton_inj] at ys dj ⊢
  grind (splits := 24) only

theorem Face.pattern_B (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksB s (trim C P) (trim C Q)) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) ∨
    SignedRows.Bpart c d a b (Q i ∩ C) (P i ∩ C) := by
  have si := (mem_B.mp hi).1
  have m : i ∈ bSet s P Q C (P i ∩ C) :=
    mem_bSet.mpr ⟨hi,Subset.refl _,(h.disj i si).symm.mono_right inter_subset_left⟩
  have size := (h.cell (T:=P i ∩ C) inter_subset_right).B_size m
  rcases size with ⟨rank,⟨p,q⟩|⟨p,q⟩⟩
  · exact Or.inl (h.Bpart si rank p q)
  · exact Or.inr (h.rev.Bpart si rank q p)

set_option maxHeartbeats 800000 in
theorem matchValue_flow {L R : Finset (ZMod N)} (diff : Four a b c d)
    (shape : Bpart a b c d L R ∨ Bpart c d a b R L) :
    matchValue L R {c} + matchValue L R {b,c,d} + matchValue L R {d} + matchValue L R {a,c,d} =
      matchValue L R {a,c} + matchValue L R {b,c} + matchValue L R {b,d} + matchValue L R {a,d} +
        matchValue L R {c,d} := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := diff
  have ba := ab.symm
  have ca := ac.symm
  have da := ad.symm
  have cb := bc.symm
  have db := bd.symm
  have dc := cd.symm
  unfold Bpart at shape
  rcases shape with
    (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩) | (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩)
  all_goals
    simp only [matchValue,ind,insert_subset_iff,singleton_subset_iff,
      disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
    simp [*]

theorem bSet_sum (s : Finset ι) (P Q : ι → Finset (ZMod N)) (sub : T ⊆ C) :
    ((bSet s P Q C T).card : ℚ) = ∑ i ∈ marksB s (trim C P) (trim C Q),
      matchValue (P i ∩ C) (Q i ∩ C) T := by
  unfold matchValue
  rw [sum_ind_eq]
  congr 2
  ext i
  simp only [mem_bSet,mem_filter,Matches]
  have iff0 : Disjoint (Q i) T ↔ Disjoint (Q i ∩ C) T := by
    refine ⟨fun h => h.mono_left inter_subset_left,fun h => disjoint_left.mpr ?_⟩
    intro x hx xt
    exact disjoint_left.mp h (mem_inter.mpr ⟨hx,sub xt⟩) xt
  rw [iff0]

set_option maxHeartbeats 800000 in
theorem Face.sum_B (h : Face A s P Q z n C a b c d) :
    (bSet s P Q C {c}).card + (bSet s P Q C {b,c,d}).card +
      (bSet s P Q C {d}).card + (bSet s P Q C {a,c,d}).card =
    (bSet s P Q C {a,c}).card + (bSet s P Q C {b,c}).card +
      (bSet s P Q C {b,d}).card + (bSet s P Q C {a,d}).card +
      (bSet s P Q C {c,d}).card := by
  apply Nat.cast_injective (R:=ℚ)
  simp only [Nat.cast_add]
  have flow := sum_congr (show marksB s (trim C P) (trim C Q) = _ from rfl)
    (fun _ hi => matchValue_flow h.letters (h.pattern_B hi))
  simp only [sum_add_distrib] at flow
  rw [bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core]),
    bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff])]
  exact flow

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Nine
namespace Research.Modulus.SignedRows
noncomputable section

private theorem nat_ind (p : Prop) [Decidable p] :
    ind p = ((if p then 1 else 0 : ℕ) : ℚ) := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 1000000 in
theorem cycle_min {a b c d : ℕ} (a3 : a ≤ 3) (b3 : b ≤ 3) (c3 : c ≤ 3) (d3 : d ≤ 3)
    (six : a + b + c + d ≤ 6) :
    ((min a b : ℕ) : ℚ) + (min b c : ℕ) + (min c d : ℕ) + (min d a : ℕ) +
      ind (a = 3) + ind (b = 3) + ind (c = 3) + ind (d = 3) ≤ (a:ℚ) + b + c + d := by
  have raw : min a b + min b c + min c d + min d a + (if a = 3 then 1 else 0) +
      (if b = 3 then 1 else 0) + (if c = 3 then 1 else 0) + (if d = 3 then 1 else 0) ≤ a+b+c+d := by
    split_ifs <;> omega
  rw [nat_ind,nat_ind,nat_ind,nat_ind]
  exact_mod_cast raw

theorem Corner.charge {w : ℚ} {u a t : ℕ} {c : Prop} (h : Corner w a t c)
    (forced : u = 3 → a = 0 ∧ ¬c) :
    w + a + t + ind (u = 3) ≤ 5 + ind (a = 3) := by
  by_cases e : u = 3
  · obtain ⟨zero,no⟩ := forced e
    rw [ind_true e]
    linarith [h.spare zero (Or.inl no),ind_nonneg (a = 3)]
  · rw [ind_false e,add_zero]
    exact h.basic

theorem Corner.at_zero {w : ℚ} {a t : ℕ} {c : Prop} (h : Corner w a t c) (zero : a = 0) :
    w + t + ind (t ≠ 1) ≤ 5 := by
  by_cases e : t = 1
  · have b := h.basic
    rw [zero,Nat.cast_zero,ind_false (by decide : (0:ℕ) ≠ 3)] at b
    rw [ind_false (not_not.mpr e)]
    linarith
  · have b := h.spare zero (Or.inr e)
    rw [zero,Nat.cast_zero] at b
    rw [ind_true e]
    linarith

theorem Edge.at_zero {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀)
    (zero : a = 0) (center : c₀) :
    u ≤ 2 ∧ w + ind (u = 1) ≤ u := by
  have ne : u ≠ 3 := fun e => (h.forced e).2.2.2.2 center
  have := h.count
  have bnd := h.basic
  rw [zero,Nat.zero_min,Nat.cast_zero,ind_false ne] at bnd
  exact ⟨by omega,by linarith⟩

private theorem parity {t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+1)
    (a : u₁ ≤ 2) (b : u₂ ≤ 2) (c : u₃ ≤ 2) (d : u₄ ≤ 2) :
    1 ≤ ind (t₁ ≠ 1) + ind (t₂ ≠ 1) + ind (t₃ ≠ 1) + ind (t₄ ≠ 1) +
        ind (u₁ = 1) + ind (u₂ = 1) + ind (u₃ = 1) + ind (u₄ = 1) := by
  have raw : t₁ ≠ 1 ∨ t₂ ≠ 1 ∨ t₃ ≠ 1 ∨ t₄ ≠ 1 ∨ u₁ = 1 ∨ u₂ = 1 ∨ u₃ = 1 ∨ u₄ = 1 := by omega
  have a1 := ind_nonneg (t₁ ≠ 1)
  have a2 := ind_nonneg (t₂ ≠ 1)
  have a3 := ind_nonneg (t₃ ≠ 1)
  have a4 := ind_nonneg (t₄ ≠ 1)
  have b1 := ind_nonneg (u₁ = 1)
  have b2 := ind_nonneg (u₂ = 1)
  have b3 := ind_nonneg (u₃ = 1)
  have b4 := ind_nonneg (u₄ = 1)
  rcases raw with e|e|e|e|e|e|e|e <;> linarith [ind_true e]

set_option maxHeartbeats 1200000 in
theorem nine_scores {a b c d t₀ t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    {w₀ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ : ℚ} {c₀ c₁ c₂ c₃ c₄ : Prop}
    (h₁ : Corner w₁ a t₁ c₁) (h₂ : Corner w₂ b t₂ c₂)
    (h₃ : Corner w₃ c t₃ c₃) (h₄ : Corner w₄ d t₄ c₄)
    (h₀ : Center w₀ (a+b+c+d) t₀ c₀)
    (e₁ : Edge v₁ u₁ a b c₁ c₂ c₀) (e₂ : Edge v₂ u₂ b c c₂ c₃ c₀)
    (e₃ : Edge v₃ u₃ c d c₃ c₄ c₀) (e₄ : Edge v₄ u₄ d a c₄ c₁ c₀)
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+t₀) :
    w₀+w₁+w₂+w₃+w₄+v₁+v₂+v₃+v₄ ≤ 24 := by
  have eq : (u₁:ℚ)+u₂+u₃+u₄ = (t₁:ℚ)+t₂+t₃+t₄+t₀ := by exact_mod_cast balance
  have core := h₀.basic
  by_cases ex : c₀ ∧ t₀ = 1
  · have sum := h₀.zero ex.1 ex.2
    have za : a = 0 := by omega
    have zb : b = 0 := by omega
    have zc : c = 0 := by omega
    have zd : d = 0 := by omega
    obtain ⟨A,E⟩ := e₁.at_zero za ex.1
    obtain ⟨B,F⟩ := e₂.at_zero zb ex.1
    obtain ⟨C,G⟩ := e₃.at_zero zc ex.1
    obtain ⟨D,H⟩ := e₄.at_zero zd ex.1
    rw [ex.2] at balance
    rw [ind_true ex] at core
    linarith only [eq,core,E,F,G,H,parity balance A B C D,
      h₁.at_zero za,h₂.at_zero zb,h₃.at_zero zc,h₄.at_zero zd]
  · have W := h₁.charge (u:=u₁) (fun u => ⟨(e₁.forced u).1,(e₁.forced u).2.2.1⟩)
    have X := h₂.charge (u:=u₂) (fun u => ⟨(e₂.forced u).1,(e₂.forced u).2.2.1⟩)
    have Y := h₃.charge (u:=u₃) (fun u => ⟨(e₃.forced u).1,(e₃.forced u).2.2.1⟩)
    have Z := h₄.charge (u:=u₄) (fun u => ⟨(e₄.forced u).1,(e₄.forced u).2.2.1⟩)
    have cost := cycle_min h₁.count h₂.count h₃.count h₄.count h₀.count
    rw [ind_false ex] at core
    linarith only [eq,core,cost,W,X,Y,Z,e₁.basic,e₂.basic,e₃.basic,e₄.basic,
      ind_nonneg (u₁ = 1),ind_nonneg (u₂ = 1),ind_nonneg (u₃ = 1),ind_nonneg (u₄ = 1)]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Single
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A C : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {z a b c d : ZMod N}

theorem Face.scores (h : Face A s P Q z n C a b c d) :
    siteW s P Q C {c,d} + siteW s P Q C {a,c} + siteW s P Q C {b,c} +
      siteW s P Q C {b,d} + siteW s P Q C {a,d} + siteW s P Q C {c} +
      siteW s P Q C {b,c,d} + siteW s P Q C {d} + siteW s P Q C {a,c,d} ≤ 24 := by
  have center := h.center
  rw [h.sum_A] at center
  have third := h.swapQ.edge.symm
  rw [pair_comm d c] at third
  exact nine_scores h.corner h.swapP.corner h.swapP.swapQ.corner h.swapQ.corner center
    h.edge h.upper_edge third h.swapP.upper_edge.symm h.sum_B

end
end Research.Modulus.SignedRows
end

end Renneson

theorem solution : type_of% @Renneson.Research.Modulus.SignedRows.Face.scores := @Renneson.Research.Modulus.SignedRows.Face.scores
