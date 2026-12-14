-- Prove2me | solution 1 for Renneson.FormalExchange.sharp_of_board
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:26:55.899893+00:00
-- url     : https://prove2.me/submissions/85dad029-b3bf-4cc3-bf45-42dbe52bb005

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
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference
import Theorems.hex_57.hex_b7.Thm_Renneson_Research_Modulus_SignedRows_Face_scores
import Theorems.hex_45.hex_cc.Thm_Renneson_Research_Modulus_SignedRows_Fixed_balanced_large
import Theorems.hex_a3.hex_06.Thm_Renneson_Research_Modulus_SignedRows_Pairs_three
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

theorem mass_pos (p q : ℕ) : 0 < mass p q := by
  unfold mass
  positivity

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

section -- FormalRows.Large
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def rankRows {ι α : Type*} (s : Finset ι) (P : ι → Finset α) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Cube
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def localMass (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : ℚ :=
  total (chosen s P Q C T) (trim C P) (trim C Q)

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

theorem localMass_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
    localMass s Q P C (C \ T) = localMass s P Q C T := by
  rw [localMass,chosen_symm _ _ _ ht,total_symm]
  rfl

theorem trim_disjoint {i : ι} (h : Disjoint (P i) (Q i)) (C : Finset α) :
    Disjoint (trim C P i) (trim C Q i) := h.mono sdiff_subset sdiff_subset

theorem Crossing.chosen (h : Crossing s P Q) (C T : Finset α) :
    Crossing (SignedRows.chosen s P Q C T) (trim C P) (trim C Q) := by
  apply (h.mono chosen_subset).strip
  intro i hi j hj x hpi hqj hc
  exact disjoint_left.mp (mem_chosen.mp hj).2.2 hqj
    ((mem_chosen.mp hi).2.1 (mem_inter.mpr ⟨hpi,hc⟩))

theorem match_count {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (C.powerset.filter (fun T => Matches C T L R)).card = 2^(C \ (L ∪ R)).card := by
  rw [← card_powerset]
  apply card_bij' (fun T _ => T \ L) (fun W _ => W ∪ (L ∩ C))
  · intro T ht
    obtain ⟨sub,_,dis⟩ := mem_filter.mp ht
    rw [mem_powerset]
    intro x h
    obtain ⟨mem,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_powerset.mp sub mem,fun e =>
      disjoint_right.mp dis mem ((mem_union.mp e).resolve_left no)⟩
  · intro W hw
    have ws := mem_powerset.mp hw
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (ws.trans sdiff_subset) inter_subset_right),
      subset_union_right,disjoint_left.mpr ?_⟩
    intro x hr hx
    rcases mem_union.mp hx with h | h
    · exact (mem_sdiff.mp (ws h)).2 (mem_union_right _ hr)
    · exact disjoint_right.mp d hr (mem_inter.mp h).1
  · intro T ht
    obtain ⟨sub,pos,_⟩ := mem_filter.mp ht
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).1
      · exact pos h
    · intro h
      by_cases hl : x ∈ L
      · exact mem_union_right _ (mem_inter.mpr ⟨hl,mem_powerset.mp sub h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hl⟩)
  · intro W hw
    ext x
    constructor
    · intro h
      obtain ⟨hu,hl⟩ := mem_sdiff.mp h
      exact (mem_union.mp hu).resolve_right (fun a => hl (mem_inter.mp a).1)
    · intro h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,fun a =>
        (mem_sdiff.mp (mem_powerset.mp hw h)).2 (mem_union_left _ a)⟩

theorem match_mass {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (2:ℚ)^(C \ (L ∪ R)).card * mass (L \ C).card (R \ C).card =
      2^C.card * mass L.card R.card := by
  have eq : (C \ (L ∪ R)).card + (L.card + R.card) =
      C.card + ((L \ C).card + (R \ C).card) := by
    have e := card_sdiff_add_card_inter C (L ∪ R)
    rw [inter_union_distrib_left,card_union_of_disjoint
      (d.mono inter_subset_right inter_subset_right),inter_comm C L,inter_comm C R] at e
    have := card_sdiff_add_card_inter L C
    have := card_sdiff_add_card_inter R C
    omega
  unfold mass
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,eq]

theorem cube_split (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (C : Finset α) :
    ∑ T ∈ C.powerset, localMass s P Q C T = 2^C.card * total s P Q := by
  unfold localMass total chosen trim
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,match_count (hd i hi),Nat.cast_pow,Nat.cast_ofNat]
  exact match_mass (hd i hi) C

theorem localMass_nonneg (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) :
    0 ≤ localMass s P Q C T := sum_nonneg fun _ _ => (mass_pos _ _).le

theorem localMass_zero (h : ∀ i ∈ s, ¬ Matches C T (P i) (Q i)) :
    localMass s P Q C T = 0 := by
  have empty : chosen s P Q C T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact h i (mem_chosen.mp hi).1 (mem_chosen.mp hi).2
  simp [localMass,empty,total]

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}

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

def Six (a b c d e f : α) : Prop :=
  Five a b c d e ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧ d ≠ f ∧ e ≠ f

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

theorem Pairs.symm (h : Pairs A s P Q z) : Pairs A s Q P (-z) :=
  ⟨h.toFixed.symm,h.board,h.right,h.left⟩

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

theorem Fixed.pairs (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Pairs A (rankRows s P 2) P Q z where
  toFixed := h.mono (filter_subset _ _)
  board := board
  left _ hi := (mem_filter.mp hi).2
  right i hi := (bal i (mem_filter.mp hi).1).symm.trans (mem_filter.mp hi).2

theorem Fixed.rank_two_count (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : (rankRows s P 2).card ≤ 3 :=
  (h.pairs board bal).count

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

theorem Crossing.le_default [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) : total s P Q ≤ 1 := by
  apply mass_bound hd h (by norm_num)
  intro i hi
  by_cases pos : 1 ≤ (P i).card + (Q i).card
  · exact (ratio_one pos).trans (by norm_num)
  have a : (P i).card = 0 := by omega
  have b : (Q i).card = 0 := by omega
  simp [ratio,a,b]

theorem Crossing.support_one [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 1 ≤ (P i).card + (Q i).card) : total s P Q ≤ 1/2 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_one (big i hi))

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

theorem Crossing.compare_one (h : Crossing s P Q) (sub : T ⊆ U)
    {i j : ι} (hi : i ∈ SignedRows.chosen s P Q C T) (hj : j ∈ SignedRows.chosen s P Q C U) (ne : i ≠ j)
    (one : (trim C P i).card = 1) : trim C P i ⊆ trim C Q j := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy,hy'⟩ := h.comparable sub hi hj ne
  rw [hx,singleton_subset_iff]
  exact (show y = x by simpa [hx] using hy) ▸ hy'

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

theorem High.lower (h : High A s P Q z) (sub : T ⊆ C) (hi : i ∈ SignedRows.chosen s P Q C T) :
    6 ≤ C.card + (trim C P i).card + (trim C Q i).card := by
  obtain ⟨si,m⟩ := mem_chosen.mp hi
  have := h.big i si
  have := h.bal i si
  have := m.size sub
  have := trim_card C P i
  have := trim_card C Q i
  omega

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

theorem High.half [NeZero N] (h : High A s P Q z) (sub : T ⊆ C) (size : C.card ≤ 5) :
    localMass s P Q C T ≤ 1/2 :=
  (h.cross.chosen C T).support_one (h.rows C T).disj (by
    intro i hi
    have := h.lower sub hi
    omega)

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Adjacent
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α : Type*} [DecidableEq α] {T U C : Finset α}

structure Adjacent (C T U : Finset α) : Prop where
  step : T ⊆ U
  sub : U ⊆ C
  size : U.card = T.card + 1

omit [DecidableEq α] in
theorem Adjacent.lower (a : Adjacent C T U) : T ⊆ C := a.step.trans a.sub

theorem Adjacent.rev (a : Adjacent C T U) : Adjacent C (C \ U) (C \ T) where
  step := sdiff_subset_sdiff (Subset.refl _) a.step
  sub := sdiff_subset
  size := by
    have := card_le_card a.sub
    rw [card_sdiff_of_subset a.lower,card_sdiff_of_subset a.sub]
    have := a.size
    omega

theorem Adjacent.flip (a : Adjacent C T U) :
    ∃ x ∈ C, x ∉ T ∧ x ∈ U ∧ U = insert x T ∧ C \ T = insert x (C \ U) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (U \ T).card = 1 by
    rw [card_sdiff_of_subset a.step,a.size]; omega)
  have both := mem_sdiff.mp (show x ∈ U \ T by simp [hx])
  have u : U = insert x T := by rw [← singleton_union,← hx,sdiff_union_of_subset a.step]
  refine ⟨x,a.sub both.1,both.2,both.1,u,?_⟩
  have xc := a.sub both.1
  ext y
  simp only [u,mem_insert,mem_sdiff]
  grind only

end

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.one_full (h : High A s P Q z) (size : C.card = 5)
    (sub : T ⊆ C) (hi : i ∈ chosen s P Q C T)
    (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ T := by
  apply h.fill sub hi
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  omega

theorem High.exterior (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1)
    (hj : j ∈ chosen s P Q C U) :
    trim C P i ⊆ trim C Q j ∧ (trim C P i).card = 1 ∧
      2 ≤ (trim C P j).card + (trim C Q j).card := by
  obtain ⟨x,xc,xt,xu,e1,e2⟩ := a.flip
  obtain ⟨pi,qi⟩ := h.one_full size a.lower hi one
  have xq : x ∈ Q i := (mem_inter.mp (show x ∈ Q i ∩ C by rw [qi]; exact mem_sdiff.mpr ⟨xc,xt⟩)).1
  have ne : i ≠ j := by
    rintro rfl
    exact disjoint_left.mp (mem_chosen.mp hj).2.2 xq xu
  obtain ⟨y,yi,yj⟩ := h.cross.comparable a.step hi hj ne
  have pos := card_pos.mpr (show (trim C P i).Nonempty from ⟨_,yi⟩)
  have p := show (trim C P i).card = 1 by omega
  have sub := h.cross.compare_one a.step hi hj ne p
  refine ⟨sub,p,?_⟩
  by_contra! no
  obtain ⟨pj,qj⟩ := h.one_full size a.sub hj (by omega)
  have pos' := card_pos.mpr (show (trim C Q j).Nonempty from ⟨_,yj⟩)
  have iy : trim C P i = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yi) (by rw [p,card_singleton])).symm
  have jy : trim C Q j = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yj) (by rw [card_singleton]; omega)).symm
  have eqi := h.residual C (chosen_subset hi)
  have eqj := h.residual C (chosen_subset hj)
  rw [pi,qi,e2,iy,card_eq_zero.mp (show (trim C Q i).card = 0 by omega)] at eqi
  rw [pj,e1,qj,jy,card_eq_zero.mp (show (trim C P j).card = 0 by omega)] at eqj
  have xu' : x ∉ C \ U := fun k => (mem_sdiff.mp k).2 xu
  simp only [disp,val_sum_id,sum_singleton,sum_empty,sum_insert xt,sum_insert xu'] at eqi eqj
  have xy : x ≠ y := by
    rintro rfl
    exact (mem_sdiff.mp yi).2 xc
  exact xy (h.board.double _ (h.neg i (chosen_subset hi) xq)
    _ (h.pos i (chosen_subset hi) (mem_sdiff.mp yi).1) (by linear_combination -eqi + eqj))

theorem High.singleton_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    localMass s P Q C U ≤ 1/4 := by
  by_cases empty : chosen s P Q C U = ∅
  · simp [localMass,empty,total]
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
  have p := (h.exterior size a hi one hj).2.1
  have sub (k : ι) (hk : k ∈ chosen s P Q C U) := (h.exterior size a hi one hk).1
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) sub
  have b := cross.support_one (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset) (by
    intro k hk
    have := (h.exterior size a hi one hk).2.2
    rw [card_sdiff_of_subset (sub k hk),p]
    omega)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip sub (Y:=∅) (fun _ _ => empty_subset _),p]
  simp only [card_empty,sdiff_empty]
  rw [show mass 1 0 = 1/2 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Opposite
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.both (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hi' : i ∈ chosen s P Q C U)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ U := by
  have pos := (mem_chosen.mp hi).2.1
  have neg := (mem_chosen.mp hi').2.negative
  have := card_le_card pos
  have := card_le_card neg
  have := card_sdiff_of_subset a.sub
  have := card_le_card a.sub
  have := a.size
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  have := trim_card C P i
  have := trim_card C Q i
  exact ⟨eq_of_subset_of_card_le pos (by omega),eq_of_subset_of_card_le neg (by omega)⟩

theorem High.survivor (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hj : j ∈ chosen s P Q C T) (ne : i ≠ j)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1)
    (r : trim C P j = trim C Q i) (t : trim C Q j = trim C P i)
    (hi' : i ∈ chosen s P Q C U) : localMass s P Q C U ≤ 1/4 := by
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  have stop : j ∉ chosen s P Q C U := by
    intro hj'
    obtain ⟨u,v⟩ := h.both size a hi hi' p q
    obtain ⟨w,x⟩ := h.both size a hj hj' pj qj
    exact ne ((h.rows C T).unique_small h.board hi hj p q pj qj
      (h.same_residual (chosen_subset hi) (chosen_subset hj) (u.trans w.symm) (v.trans x.symm)))
  have unique : chosen s P Q C U = {i} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hi',?_⟩
    intro k hk
    by_contra no
    have jk : j ≠ k := fun eq => stop (eq.symm ▸ hk)
    have sub := h.cross.compare_one a.step hj hk jk pj
    rw [r] at sub
    obtain ⟨x,hx,hy⟩ := h.cross.chosen C U k hk i hi' no
    exact disjoint_left.mp ((h.rows C U).disj k hk) hx (sub hy)
  norm_num [localMass,unique,total,p,q,mass]

theorem High.opposite_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)) :
    localMass s P Q C U ≤ 1/4 := by
  obtain ⟨i,hi,j,hj,ne,p,q,r,t⟩ := pair
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  by_cases si : i ∈ chosen s P Q C U
  · exact h.survivor size a hi hj ne p q r t si
  by_cases sj : j ∈ chosen s P Q C U
  · exact h.survivor size a hj hi ne.symm pj qj t.symm r.symm sj
  let X := trim C P i ∪ trim C P j
  have two : X.card = 2 := by
    unfold X
    rw [r,card_union_of_disjoint ((h.rows C T).disj i hi),p,q]
  have pin (k : ι) (hk : k ∈ chosen s P Q C U) : X ⊆ trim C Q k :=
    union_subset (h.cross.compare_one a.step hi hk (fun eq => si (eq.symm ▸ hk)) p)
      (h.cross.compare_one a.step hj hk (fun eq => sj (eq.symm ▸ hk)) pj)
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) pin
  have b := cross.le_default (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),two]
  simp only [card_empty,sdiff_empty]
  rw [show mass 2 0 = 1/4 by norm_num [mass]]
  linarith

theorem High.heavy_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (heavy : 3/8 < localMass s P Q C T) : localMass s P Q C U ≤ 1/4 := by
  by_cases pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)
  · exact h.opposite_neighbor size a pair
  by_cases small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card ≤ 1
  · obtain ⟨i,hi,one⟩ := small
    exact h.singleton_neighbor size a hi one
  exact False.elim ((not_le.mpr heavy) ((h.cross.chosen C T).support_two (h.rows C T).disj
    (by intro i hi; by_contra! no; exact small ⟨i,hi,by omega⟩) pair))

theorem High.adjacent [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U) :
    localMass s P Q C T + localMass s P Q C U ≤ 3/4 := by
  by_cases lo : 3/8 < localMass s P Q C T
  · linarith [h.heavy_neighbor size a lo,h.half a.lower size.le]
  by_cases hi : 3/8 < localMass s P Q C U
  · rw [← localMass_symm _ _ _ a.sub] at hi
    have other := h.symm.heavy_neighbor size a.rev hi
    rw [localMass_symm _ _ _ a.lower] at other
    linarith [h.half a.sub size.le]
  linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Six
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U D : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.internal [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T) :
    T.card = 3 ∧ ∃ i ∈ s, P i = T ∧ Q i = C \ T := by
  have small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card < 1 := by
    by_contra! no
    exact (not_le.mpr heavy) ((h.cross.chosen C T).support_one (h.rows C T).disj no)
  obtain ⟨i,hi,tiny⟩ := small
  have si := chosen_subset hi
  have := h.big i si
  have := h.bal i si
  have := (mem_chosen.mp hi).2.size sub
  have := trim_card C P i
  have := trim_card C Q i
  obtain ⟨p,q⟩ := h.fill sub hi (by omega)
  have pi : P i = T := (eq_of_subset_of_card_le inter_subset_left
    (show (P i).card ≤ (P i ∩ C).card by omega)).symm.trans p
  have qi : Q i = C \ T := (eq_of_subset_of_card_le inter_subset_left
    (show (Q i).card ≤ (Q i ∩ C).card by omega)).symm.trans q
  exact ⟨by rw [← pi]; omega,i,si,pi,qi⟩

theorem High.forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T)
    (small : D.card = 2) (below : D ⊆ T) : localMass s P Q C D = 0 := by
  obtain ⟨three,i,hi,pi,qi⟩ := h.internal size sub heavy
  apply localMass_zero
  intro j hj agree
  by_cases ne : j = i
  · subst j
    have := card_le_card agree.1
    rw [pi,inter_eq_left.mpr sub] at this
    omega
  obtain ⟨x,hx,hy⟩ := h.cross j hj i hi ne
  rw [qi] at hy
  exact (mem_sdiff.mp hy).2 (below (agree.1 (mem_inter.mpr ⟨hx,(mem_sdiff.mp hy).1⟩)))

theorem disp_full (sub : T ⊆ C) :
    disp T (C \ T) = (∑ x ∈ T, x) + (∑ x ∈ T, x) - ∑ x ∈ C, x := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f:=fun x => x) sub]
  abel

theorem High.unique_forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (st : T ⊆ C) (su : U ⊆ C)
    (ht : 1/2 < localMass s P Q C T) (hu : 1/2 < localMass s P Q C U)
    (small : D.card = 2) (dt : D ⊆ T) (du : D ⊆ U) : T = U := by
  obtain ⟨t,i,hi,pi,qi⟩ := h.internal size st ht
  obtain ⟨u,j,hj,pj,qj⟩ := h.internal size su hu
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ D).card = 1 by rw [card_sdiff_of_subset dt,t,small])
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (U \ D).card = 1 by rw [card_sdiff_of_subset du,u,small])
  have tx : x ∈ T := (mem_sdiff.mp (show x ∈ T \ D by simp [hx])).1
  have uy : y ∈ U := (mem_sdiff.mp (show y ∈ U \ D by simp [hy])).1
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  rw [pi,qi,pj,qj,disp_full st,disp_full su,← sum_sdiff (f:=fun x => x) dt,
    ← sum_sdiff (f:=fun x => x) du,hx,hy,sum_singleton,sum_singleton] at eq
  have xy := h.board.double x (h.pos i hi (by rw [pi]; exact tx))
    y (h.pos j hj (by rw [pj]; exact uy)) (by linear_combination eq)
  rw [← sdiff_union_of_subset dt,← sdiff_union_of_subset du,hx,hy,xy]

theorem sum_half_of_compensation {β : Type*} (V : Finset β) (f : β → ℚ)
    (bound : ∀ T ∈ V, f T ≤ 1) (count : (V.filter (fun T => 1/2 < f T)).card ≤
      (V.filter (fun T => f T = 0)).card) : ∑ T ∈ V, f T ≤ V.card / 2 := by
  have le : ∑ T ∈ V, f T ≤ ∑ T ∈ V, (1 + ind (1/2 < f T) - ind (f T = 0))/2 := by
    apply sum_le_sum
    intro T ht
    by_cases zero : f T = 0
    · norm_num [zero,ind]
    by_cases big : 1/2 < f T
    · rw [ind_true big,ind_false zero]
      linarith [bound T ht]
    · rw [ind_false big,ind_false zero]
      linarith
  rw [← sum_div,sum_sub_distrib,sum_add_distrib,sum_ind_eq,sum_ind_eq,sum_const,nsmul_eq_mul] at le
  have cast : ((V.filter (fun T => 1/2 < f T)).card : ℚ) ≤
      (V.filter (fun T => f T = 0)).card := by exact_mod_cast count
  linarith

theorem High.six [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    {V : Finset (Finset (ZMod N))} (sub : ∀ T ∈ V, T ⊆ C)
    (pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T) :
    ∑ T ∈ V, localMass s P Q C T ≤ V.card / 2 := by
  apply sum_half_of_compensation
  · exact fun T _ => (h.cross.chosen C T).le_default (h.rows C T).disj
  let W := V.filter (fun T => 1/2 < localMass s P Q C T)
  have exists_good (T : Finset (ZMod N)) (ht : T ∈ W) :
      ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    exact pair T tv (h.internal size (sub T tv) big).1
  choose! g good using exists_good
  apply card_le_card_of_injOn g
  · intro T ht
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    obtain ⟨dv,two,below⟩ := good T ht
    exact mem_filter.mpr ⟨dv,h.forbidden size (sub T tv) big two below⟩
  · intro T ht U hu same
    obtain ⟨tv,bt⟩ := mem_filter.mp ht
    obtain ⟨uv,bu⟩ := mem_filter.mp hu
    obtain ⟨_,two,dt⟩ := good T ht
    exact h.unique_forbidden size (sub T tv) (sub U uv) bt bu two dt
      (by rw [same]; exact (good U hu).2.2)

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Sites
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def Test (T X Y : Finset α) : Prop := ¬ X ⊆ T ∧ ¬ Disjoint Y T

variable [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α} {C T X Y : Finset α}
variable {V : Finset (Finset α)} {i : ι}

def Cover (s : Finset ι) (P Q : ι → Finset α) (C : Finset α)
    (V : Finset (Finset α)) : Prop :=
  ∀ T ⊆ C, ∀ i ∈ s, Matches C T (P i) (Q i) → T ∈ V

omit [DecidableEq α] in
theorem Meets.symm (h : Meets s P Q X Y) : Meets s Q P Y X :=
  fun i hi => (h i hi).symm

theorem Meets.test (h : Meets s P Q X Y) (sub : Y ⊆ C)
    (hi : i ∈ s) (mat : Matches C T (P i) (Q i)) : Test T X Y := by
  obtain ⟨x,hx,xq⟩ := not_disjoint_iff.mp (h i hi).1
  obtain ⟨y,hy,yp⟩ := not_disjoint_iff.mp (h i hi).2
  exact ⟨fun no => disjoint_left.mp mat.2 xq (no hx),
    not_disjoint_iff.mpr ⟨y,hy,mat.1 (mem_inter.mpr ⟨yp,sub hy⟩)⟩⟩

theorem Cover.sum (h : Cover s P Q C V) (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) :
    2^C.card * total s P Q ≤ ∑ T ∈ V, localMass s P Q C T := by
  rw [← cube_split hd C]
  let W := C.powerset ∪ V
  have one : ∑ T ∈ C.powerset, localMass s P Q C T ≤ ∑ T ∈ W, localMass s P Q C T :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => localMass_nonneg _ _ _ _ _)
  apply le_trans one
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro T ht no
  apply localMass_zero
  intro i hi mat
  exact no (h T (mem_powerset.mp ((mem_union.mp ht).resolve_right no)) i hi mat)

theorem sum_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {f : β → ℚ} (nonneg : ∀ x, 0 ≤ f x) {b : ℚ} (h : ∑ x ∈ Y, f x ≤ b) :
    ∑ x ∈ insert y Y, f x ≤ f y + b := by
  by_cases mem : y ∈ Y
  · rw [insert_eq_of_mem mem]
    exact h.trans (le_add_of_nonneg_left (nonneg y))
  · rw [sum_insert mem]
    exact add_le_add_right h _

theorem card_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {n : ℕ} (h : Y.card ≤ n) : (insert y Y).card ≤ n+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right h _)

theorem eq4 {a b c d : α} {T : Finset α} (sub : T ⊆ {a,b,c,d}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

theorem eq5 {a b c d e : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

theorem eq6 {a b c d e f : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e,f}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e,f} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) ∧ (f ∈ T ↔ f ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he,hf⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Lists
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}

set_option maxHeartbeats 1500000 in
theorem cover_one {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d}) :
    Cover s P Q {a,b,c,d}
      {{c},{d},{a,c},{a,d},{b,c},{b,d},{c,d},{a,c,d},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cdab {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,b}) :
    Cover s P Q {a,b,c,d}
      {{a,c},{a,d},{b,c},{b,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 t1 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d}) :
    Cover s P Q {a,b,c,d,e}
      {{d},{a,c},{a,d},{b,d},{c,d},{d,e},{a,c,d},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cdae {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,e}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{a,d},{c,e},{d,e},{a,c,e},{a,d,e},{b,c,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_ceaf {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{c,f},{d,f},{a,c,d},{a,c,f},{a,d,e},{a,d,f},{b,c,f},{b,d,f},{c,d,f},{d,e,f},{a,c,d,f},{a,d,e,f},{b,c,d,f},{b,d,e,f}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

end
end Research.Modulus.SignedRows
end

section -- FormalRows.PairBounds
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}

set_option maxHeartbeats 1500000 in
theorem High.cap_cdab [NeZero N] (h : High A s P Q z)
    {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,b}) :
    total s P Q ≤ 1/8 := by
  have bound : 2^(#({a,b,c,d} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d} {a,c} +
        localMass s P Q {a,b,c,d} {a,d} +
        localMass s P Q {a,b,c,d} {b,c} +
        localMass s P Q {a,b,c,d} {b,d} := by
    apply le_trans ((cover_cdab letters r0 r1).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  have size : (#({a,b,c,d} : Finset _)) = 4 := by simp [ab,ac,ad,bc,bd,cd]
  have s0 := h.half (C:={a,b,c,d}) (T:={a,c}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d}) (T:={a,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d}) (T:={b,c}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d}) (T:={b,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d}) :
    total s P Q ≤ 1/8 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {d} +
        localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {a,d} +
        localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {c,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,c,d} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,d} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead letters r0 r1).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={d}) (U:={d,e}) size
    ⟨by simp [singleton_subset_iff],by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [de]⟩
  have p1 := h.adjacent (T:={a,c}) (U:={a,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ac,ad,cd]⟩
  have p2 := h.adjacent (T:={a,d}) (U:={a,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ad,ae,de]⟩
  have p3 := h.adjacent (T:={c,d}) (U:={b,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bc,bd,cd]⟩
  have p4 := h.adjacent (T:={b,d}) (U:={b,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bd,be,de]⟩
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cdae [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,e}) :
    total s P Q ≤ 1/8 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {a,d} +
        localMass s P Q {a,b,c,d,e} {c,e} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,c,e} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,e} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cdae letters r0 r1).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have s0 := h.half (C:={a,b,c,d,e}) (T:={a,c}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d,e}) (T:={a,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d,e}) (T:={c,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s4 := h.half (C:={a,b,c,d,e}) (T:={a,c,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s5 := h.half (C:={a,b,c,d,e}) (T:={a,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s6 := h.half (C:={a,b,c,d,e}) (T:={b,c,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s7 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_ceaf [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f}) :
    total s P Q ≤ 1/8 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{a,d},{c,f},{d,f},{a,c,d},{a,c,f},{a,d,e},{a,d,f},{b,c,f},{b,d,f},{c,d,f},{d,e,f},{a,c,d,f},{a,d,e,f},{b,c,d,f},{b,d,e,f}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_ceaf letters r0 r1).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [ad] at three
    · simp [cf] at three
    · simp [df] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{c,f},by simp [V],card_pair cf,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{d,f},by simp [V],card_pair df,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{c,f},by simp [V],card_pair cf,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{d,f},by simp [V],card_pair df,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · simp [ac,ad,af,cd,cf,df] at three
    · simp [ad,ae,af,de,df,ef] at three
    · simp [bc,bd,bf,cd,cf,df] at three
    · simp [bd,be,bf,de,df,ef] at three
  have count : V.card ≤ 16 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 16 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Multiple
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j k : ι}

theorem Pairs.two (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 2 ≤ s.card) : total t P Q ≤ 1/8 := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
  have mi := meet i hi
  have mj := meet j hj
  by_cases q : Disjoint (Q i) (Q j)
  case neg =>
    obtain ⟨a,b,c,d,e,l,pi,qi,pj,qj⟩ := h.shared hi hj ne q
    rw [pi,qi] at mi
    rw [pj,qj] at mj
    exact high.cap_cead l mi mj
  by_cases p : Disjoint (P i) (P j)
  case neg =>
    obtain ⟨a,b,c,d,e,l,qi,pi,qj,pj⟩ := h.symm.shared hi hj ne p
    rw [pi,qi] at mi
    rw [pj,qj] at mj
    rw [← total_symm]
    exact high.symm.cap_cead l mi.symm mj.symm
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ne
  rw [pi,qi] at mi
  rw [pj,qj] at mj
  simp only [pi,qi,pj,qj,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at p q
  by_cases ed : e = d
  · subst e
    by_cases fb : f = b
    · subst f
      exact high.cap_cdab one mi mj
    have letters : Five a b c d f := by unfold Five Four at *; grind only
    exact high.cap_cdae letters mi mj
  by_cases fb : f = b
  · subst f
    have letters : Five c d a b e := by unfold Five Four at *; grind only
    rw [← total_symm]
    exact high.symm.cap_cdae letters mi.symm mj.symm
  have letters : Six a b c d e f := by unfold Six Five Four at *; grind only
  exact high.cap_ceaf letters mi mj

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Decompose
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

def higher (s : Finset ι) (P : ι → Finset (ZMod N)) : Finset ι :=
  s.filter (fun i => (P i).card ≠ 2)

theorem Fixed.higher (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (big : ∀ i ∈ s, 2 ≤ (P i).card) : High A (SignedRows.higher s P) P Q z where
  toFixed := h.mono (filter_subset _ _)
  board := board
  bal i hi := bal i (mem_filter.mp hi).1
  big i hi := by
    obtain ⟨si,ne⟩ := mem_filter.mp hi
    have := big i si
    omega

theorem Fixed.meets (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) :
    ∀ i ∈ rankRows s P 2, Meets (SignedRows.higher s P) P Q (P i) (Q i) := by
  intro i hi j hj
  obtain ⟨si,eq⟩ := mem_filter.mp hi
  obtain ⟨sj,ne⟩ := mem_filter.mp hj
  have ij : i ≠ j := by rintro rfl; exact ne eq
  have hc := h.crossing_of_balanced board.valid bal
  exact ⟨not_disjoint_iff.mpr (hc i si j sj ij),not_disjoint_iff.mpr (hc.symm i si j sj ij)⟩

theorem total_higher (bal : ∀ i ∈ s, (P i).card = (Q i).card) :
    total s P Q = (rankRows s P 2).card / 16 + total (higher s P) P Q := by
  unfold total rankRows higher
  rw [← sum_filter_add_sum_filter_not s (fun i => (P i).card = 2)]
  congr 1
  have eq : ∀ i ∈ s.filter (fun i => (P i).card = 2), mass (P i).card (Q i).card = 1/16 := by
    intro i hi
    obtain ⟨si,two⟩ := mem_filter.mp hi
    rw [← bal i si,two]
    norm_num [mass]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  ring

theorem Fixed.balanced_multiple [NeZero N] (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card)
    (multiple : 2 ≤ (rankRows s P 2).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 1/4 := by
  have pairs := h.pairs board bal
  have high := h.higher board bal big
  have meet := h.meets board bal
  have count := pairs.count
  change total s P Q ≤ 1/4
  rw [total_higher bal]
  by_cases two : (rankRows s P 2).card = 2
  · have := pairs.two high meet multiple
    rw [two]
    push_cast
    linarith
  have three : (rankRows s P 2).card = 3 := by omega
  have := pairs.three high meet three.ge
  rw [three]
  push_cast
  linarith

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

theorem Face.size (h : Face A s P Q z n C a b c d) : C.card = 4 := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h.letters
  simp [h.core,ab,ac,ad,bc,bd,cd]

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

theorem Face.bound (h : Face A s P Q z n C a b c d) : total s P Q ≤ 51/256 := by
  have cov := cover_one h.letters h.meets
  rw [← h.core] at cov
  have bound : 2^C.card * total s P Q ≤
      localMass s P Q C {c} + localMass s P Q C {d} + localMass s P Q C {a,c} +
      localMass s P Q C {a,d} + localMass s P Q C {b,c} + localMass s P Q C {b,d} +
      localMass s P Q C {c,d} + localMass s P Q C {a,c,d} + localMass s P Q C {b,c,d} := by
    apply le_trans (cov.sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q C)
    exact le_of_eq (sum_singleton _ _)
  have w := h.scores
  rw [h.size] at bound
  unfold siteW score at w
  unfold localMass at bound
  linarith only [w,bound]

theorem Fixed.balanced_single (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card)
    (single : (rankRows s P 2).card = 1) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (rankRows s P 2).card by omega)
  have pairs := h.pairs board bal
  have p := pairs.left i hi
  have q := pairs.right i hi
  obtain ⟨a,b,_,pi⟩ := card_eq_two.mp p
  obtain ⟨c,d,_,qi⟩ := card_eq_two.mp q
  have letters := pair_disj p q (pairs.disj i hi) pi qi
  have meet := h.meets board bal i hi
  rw [pi,qi] at meet
  have face : Face A (SignedRows.higher s P) P Q z (fun k => (P k).card) {a,b,c,d} a b c d :=
    ⟨h.higher board bal big,letters,rfl,meet,fun _ _ => rfl⟩
  change total s P Q ≤ 67/256
  rw [total_higher bal,single,Nat.cast_one]
  linarith only [face.bound]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Main
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.balanced_small (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  by_cases none : (rankRows s P 2).card = 0
  · have large (i : ι) (hi : i ∈ s) : 3 ≤ (P i).card := by
      have ne : (P i).card ≠ 2 := by
        intro eq
        have := card_pos.mpr (show (rankRows s P 2).Nonempty from ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩)
        omega
      have := big i hi
      omega
    exact (h.balanced_large board bal large).trans (by norm_num)
  by_cases one : (rankRows s P 2).card = 1
  · exact h.balanced_single board bal big one
  exact (h.balanced_multiple board bal big (by omega)).trans (by norm_num)

theorem Fixed.balanced_slope (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      67/256 + 3/512 - (3/512) * (rankRows s P 2).card := by
  by_cases multiple : 2 ≤ (rankRows s P 2).card
  · have count : ((rankRows s P 2).card : ℚ) ≤ 3 := by exact_mod_cast h.rank_two_count board bal
    linarith only [count,h.balanced_multiple board bal big multiple]
  · have count : ((rankRows s P 2).card : ℚ) ≤ 1 := by
      exact_mod_cast (show (rankRows s P 2).card ≤ 1 by omega)
    linarith only [count,h.balanced_small board bal big]

end
end Research.Modulus.SignedRows
end

section -- FormalExchange.Standard
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M]

theorem sharp_of_board (board : Board A) : Sharp A where
  twos h bal := h.rank_two_count board bal
  bound h bal big e he := by
    rcases he with rfl | rfl
    · simpa only [zero_mul,add_zero,sub_zero] using h.balanced_small board bal big
    · exact h.balanced_slope board bal big

end
end FormalExchange
end

end Renneson

theorem solution : type_of% @Renneson.FormalExchange.sharp_of_board := @Renneson.FormalExchange.sharp_of_board
