-- Prove2me | solution 1 for Renneson.FormalExchange.common_Q_bound
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:32:09.93217+00:00
-- url     : https://prove2.me/submissions/4a0f05df-b22d-4f0f-a7a9-2e9834e70df9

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
import Theorems.hex_15.hex_57.Thm_Renneson_Research_Modulus_SignedRows_Fixed_gain_one
import Theorems.hex_b3.hex_c4.Thm_Renneson_Research_Modulus_SignedRows_bollobas
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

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

section -- FormalCuts.Exchange
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

open Research.Modulus.SignedRows
variable {P Q U V : Finset G}

omit [DecidableEq G] in
lemma dblStamp_iff :
    dblStamp b P = dblStamp a Q ↔
      P.card = Q.card ∧ b+b+P.val.sum = a+a+Q.val.sum := by
  simp only [dblStamp,wordVal, Prod.mk_add_mk, Prod.mk.injEq, add_left_inj]
  rw [and_comm, add_comm (b+b), add_comm (a+a)]
  rfl

end
end FormalCuts
end

section -- FormalRows.Imbalance
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

private theorem adjacent_binom (q : ℕ) :
    (2*q+4).choose (q+1) ≤ 4 * (2*q+2).choose q := by
  have a := Nat.add_one_mul_choose_eq (2*q+3) q
  have b := Nat.choose_mul_succ_eq (2*q+2) q
  rw [show 2*q+2+1-q = q+3 by omega] at b
  have pos : 0 < (q+1)*(q+3) := by positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (2*q+4) * ((2*q+2).choose q * (2*q+3)) := by
      rw [← mul_assoc, ← a, mul_assoc (2*q+4), ← b]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((2*q+2).choose q)
        (show (2*q+4)*(2*q+3) ≤ 4*((q+1)*(q+3)) by nlinarith)
      convert h using 1 <;> ring

private theorem ratio_boundary (q : ℕ) :
    4 * (2*q+2).choose q ≤ 2^(2*q+2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 2*(q+1)+2 = 2*q+2+2 by omega, pow_add]
    calc
      _ ≤ 4 * (4 * (2*q+2).choose q) := Nat.mul_le_mul_left _ (adjacent_binom q)
      _ ≤ _ := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left 4 ih

theorem ratio_imbalance {p q : ℕ} (h : q+2 ≤ p) : ratio p q ≤ 1/4 := by
  have bound : 4 * (p+q).choose q ≤ 2^(p+q) := by
    induction p, h using Nat.le_induction with
    | base =>
      rw [show q+2+q = 2*q+2 by omega]
      exact ratio_boundary q
    | succ p hp ih =>
      rw [show p.succ+q = p+q+1 by omega, pow_succ]
      have a := Nat.choose_mul_succ_eq (p+q) q
      rw [show p+q+1-q = p+1 by omega] at a
      have step : (p+q+1).choose q ≤ (p+q).choose q * 2 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
        rw [← a, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (Nat.mul_le_mul_left 4 step).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right 2 ih)
  unfold ratio
  rw [Nat.choose_symm_add]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ) < 4)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast bound

end
end Research.Modulus.SignedRows
end

section -- FormalCuts.Orientation
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (cross : Crossing s P Q)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    Crossing s P (fun i => Q i \ H) := by
  intro i hi j hj ne
  obtain ⟨x,hx,hx'⟩ := cross i hi j hj ne
  exact ⟨x,hx,mem_sdiff.mpr ⟨hx',fun h => disjoint_left.mp (hd i hi) hx (fixed i hi h)⟩⟩

lemma mass_strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    ∑ i ∈ s, mass (P i).card (Q i).card =
      1 / 2^H.card * ∑ i ∈ s, mass (P i).card ((Q i)\H).card := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simpa only [add_zero, card_sdiff_add_card_eq_card (fixed i hi), mass, zero_add]
    using mass_remove (P i).card ((Q i)\H).card 0 H.card

end
end FormalCuts
end

section -- FormalLayers.Family
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}

omit [DecidableEq G] in
lemma mem_full {i : Finset G × Finset G} :
    i ∈ full A b a ↔ FullRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos, mem_powerset.mpr h.neg⟩

omit [DecidableEq G] in
lemma FullRow.balanced (h : FullRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1

omit [DecidableEq G] in
lemma FullRow.eq (h : FullRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2

end
end FormalLayers
end

section -- FormalExchange.Full
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma mem_higher {i : Inventory M} :
    i ∈ higher A b a ↔ FullRow A b a i.1 i.2 ∧ 2 ≤ i.1.card := by
  rw [higher,mem_filter,mem_full]

lemma full_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (full A b a) Prod.fst Prod.snd ((a+a)-(b+b)) where
  pos _ hi := (mem_full.mp hi).pos
  neg _ hi := (mem_full.mp hi).neg
  disj _ hi := (mem_full.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (b+b)]
    exact (mem_full.mp hi).eq

lemma full_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (full A b a) Prod.fst Prod.snd :=
  (full_fixed A b a).crossing_of_balanced hv (fun _ hi => (mem_full.mp hi).balanced)

lemma higher_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (higher A b a) Prod.fst Prod.snd ((a+a)-(b+b)) :=
  (full_fixed A b a).mono (filter_subset ..)

lemma higher_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (higher A b a) Prod.fst Prod.snd :=
  (full_cross hv b a).mono (filter_subset ..)

end
end FormalExchange
end

section -- FormalExchange.Totals
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {m j : ℤ}

omit [NeZero M] in
lemma mass_balanced (p q : ℕ) (h : p = q) : mass p q = 1 / 4^p := by
  subst q
  rw [mass,pow_add, ← mul_pow]
  norm_num

end
end FormalExchange
end

section -- FormalExchange.RowMass
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {s : Finset (Inventory M)}

lemma rMass_cast (h : s ⊆ higher A b a) :
    rMass s = ((∑ i ∈ s, mass i.1.card i.2.card : ℚ):ℝ) := by
  rw [rMass,Rat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mass_balanced _ _ (mem_higher.mp (h hi)).1.balanced]
  push_cast
  rfl

lemma strip_Q_fixed (s : Finset (Inventory M)) (sub : s ⊆ higher A b a)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    Fixed A s Prod.fst (fun i => i.2\H) ((a+a)-(b+b) - disp ∅ H) := by
  simpa only [sdiff_empty] using ((higher_fixed A b a).mono sub).strip
    (X:=∅) (fun _ _ => empty_subset _) fixed

lemma card_Q_strip (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (fixed : ∀ i ∈ s, H ⊆ i.2) (i : Inventory M) (hi : i ∈ s) :
    i.1.card = (i.2\H).card + H.card :=
  (mem_higher.mp (sub hi)).1.balanced.trans (card_sdiff_add_card_eq_card (fixed i hi)).symm

end
end FormalExchange
end

section -- FormalExchange.Common
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {s : Finset (Inventory M)}
variable {j : ℤ}

lemma common_Q_bound (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (pos : 1 ≤ j) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    rMass s ≤ helperLimit j := by
  have K := strip_Q_fixed s sub H fixed
  have len := card_Q_strip sub H fixed
  rw [rMass_cast sub, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed,size]
  have zero : (0:ℚ) ≤ 1 / 2^j.toNat := by positivity
  by_cases e : j = 1
  · have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi => by
      rw [len i hi,size,e]; rfl
    have low : ∀ i ∈ s, 1 ≤ (i.2\H).card := by
      intro i hi
      have := gain i hi
      have := (mem_higher.mp (sub hi)).2
      omega
    have h := mul_le_mul_of_nonneg_left (K.gain_one board gain low) zero
    have w := (Rat.cast_le (K:=ℝ)).mpr h
    apply w.trans
    norm_num [helperLimit,e]
  · have g := higher_cross board.valid b a
    have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj) (g.mono sub) H fixed
    have bound := mass_bound K.disj cross (by norm_num : (0:ℚ) ≤ 1/4) (fun i hi =>
      ratio_imbalance (by have := len i hi; omega))
    have w := (Rat.cast_le (K:=ℝ)).mpr (mul_le_mul_of_nonneg_left bound zero)
    apply w.trans
    rw [helperLimit,if_neg e,pow_add]
    push_cast
    exact le_of_eq (by ring)

end
end FormalExchange
end

end Renneson

theorem solution : type_of% @Renneson.FormalExchange.common_Q_bound := @Renneson.FormalExchange.common_Q_bound
