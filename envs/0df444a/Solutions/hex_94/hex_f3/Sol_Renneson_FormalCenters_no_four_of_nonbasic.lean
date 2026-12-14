-- Prove2me | solution 1 for Renneson.FormalCenters.no_four_of_nonbasic
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:26:16.888106+00:00
-- url     : https://prove2.me/submissions/c5a7bd04-bf31-4f8a-8d94-3d58bd604eae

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
import Theorems.hex_dc.hex_df.Thm_Renneson_Research_Modulus_four_path_cycle
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- BinaryOrbit
namespace Research.Modulus
open Finset

private theorem binary_difference_val {a b n M : ℕ} (hm : 2^(n-1) ≤ M) (hab : a < b) (hb : b < n) :
    ((2 : ZMod M)^b - 2^a).val = (2:ℕ)^b - 2^a := by
  have hba := Nat.pow_le_pow_right (n:=2) (by decide) hab.le
  have hbm := Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ n-1 by omega)
  have hpos : 0 < (2:ℕ)^a := by positivity
  have hcast : ((2^b-2^a : ℕ) : ZMod M) = (2 : ZMod M)^b-2^a := by
    rw [Nat.cast_sub hba]; norm_num
  rw [←hcast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem binaryCoins_card_of_large {n M : ℕ} (hm : 2^(n-1) ≤ M) :
    (binaryCoins n M).card = n := by
  have diff {i j : ℕ} (hij : i<j) (hj : j<n) (he : (2 : ZMod M)^i=2^j) : False := by
    have hv := binary_difference_val hm hij hj
    rw [←he,sub_self] at hv
    simp only [ZMod.val_zero] at hv
    have hlt := Nat.pow_lt_pow_right (a:=2) (by decide) hij
    omega
  calc (binaryCoins n M).card = (range n).card := card_image_iff.mpr (by
         intro i hi j hj he
         rcases lt_trichotomy i j with hij|hij|hij
         · exact (diff hij (mem_range.mp hj) he).elim
         · exact hij
         · exact (diff hij (mem_range.mp hi) he.symm).elim)
       _ = n := card_range n

end Research.Modulus
end

section -- EndpointWitnesses
namespace Research.Modulus.Witness

variable {N : ℕ} [NeZero N]

/-- Anchored sums distinguish subsets of all labels other than the anchor. -/
theorem anchored_sum_injective {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) :
    (↑(A.erase a).powerset : Set (Finset (ZMod M))).InjOn
      (fun S => S.val.sum-S.card • a) := by
  classical
  let B := A.erase a
  let eval (S : Finset (ZMod M)) := S.val.sum-S.card • a
  have direction (S T : Finset (ZMod M)) (hs : S ⊆ B) (ht : T ⊆ B)
      (len : T.card ≤ S.card) (eq : eval S=eval T) : S=T := by
    let k := S.card-T.card
    have slots : k+T.card=S.card := Nat.sub_add_cancel len
    have mem : ∀ x ∈ T.val+Multiset.replicate k a, x ∈ A := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact Finset.mem_of_mem_erase (ht hx)
      · exact Multiset.eq_of_mem_replicate hx ▸ ha
    have length : (T.val+Multiset.replicate k a).card=S.val.card := by
      simpa [add_comm,Multiset.card_add] using slots
    have sum : (T.val+Multiset.replicate k a).sum=S.val.sum := by
      change S.val.sum-S.card • a=T.val.sum-T.card • a at eq
      rw [← slots,add_smul] at eq
      rw [Multiset.sum_add,Multiset.sum_replicate]
      abel_nf at eq ⊢
      linear_combination -eq
    have same := subword_eq_of_valid hv
      (Finset.val_le_iff.mpr (hs.trans (Finset.erase_subset a A))) mem length sum
    have non (U : Finset (ZMod M)) (h : U ⊆ B) : ∀ x ∈ U.val, x ≠ a :=
      fun x hx => (Finset.mem_erase.mp (h hx)).1
    have empty : (Multiset.replicate k a).filter (· ≠ a)=0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (Multiset.eq_of_mem_replicate hx))
    have same' := congrArg (fun w : Multiset (ZMod M) => w.filter (· ≠ a)) same
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr (non T ht),
      Multiset.filter_eq_self.mpr (non S hs),empty,add_zero] at same'
    exact Finset.val_inj.mp same'.symm
  have inj : (↑B.powerset : Set (Finset (ZMod M))).InjOn eval := by
    intro S hS T hT eq
    have hs := Finset.mem_powerset.mp hS
    have ht := Finset.mem_powerset.mp hT
    rcases le_total T.card S.card with h | h
    · exact direction S T hs ht h eq
    · exact (direction T S ht hs h eq.symm).symm
  exact inj

end Research.Modulus.Witness
end

section -- FormalExchange.Arrows
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

end
end FormalExchange
end

section -- FormalReduction.Projection
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

end FullFiber

section Cyclic

variable {N m : ℕ}

/-- The canonical reduction from modulus 2m to modulus m. -/
def foldMap (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) (ZMod m)

/-- The only possible obstruction to injective doubling in a cyclic
group is its unique nonzero involution, including for odd moduli. -/
theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)

theorem foldMap_eq_zero_iff [NeZero m] (x : ZMod (2*m)) :
    foldMap m x = 0 ↔ x+x = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    ← two_mul, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

theorem foldMap_eq_iff [NeZero m] (x y : ZMod (2*m)) :
    foldMap m x = foldMap m y ↔ x+x = y+y := by
  rw [← sub_eq_zero, ← map_sub, foldMap_eq_zero_iff, ← sub_eq_zero (a := x+x),
    show (x-y)+(x-y) = (x+x)-(y+y) by abel]

theorem foldMap_kernel [NeZero m] (x : ZMod (2*m)) (hx : foldMap m x = 0) :
    x = 0 ∨ x = (m : ZMod (2*m)) := by
  have h : -x = x := neg_eq_iff_add_eq_zero.mpr ((foldMap_eq_zero_iff x).mp hx)
  rcases (ZMod.neg_eq_self_iff _).mp h with h | h
  · exact Or.inl h
  · have hv : x.val = m := by omega
    exact Or.inr (by simpa only [hv] using (ZMod.natCast_zmod_val x).symm)

theorem half_ne_zero [NeZero m] : (m : ZMod (2*m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by have := NeZero.pos m; omega)

end Cyclic
end Research.Modulus
end

section -- FormalReduction.Affine
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

/-- Affine changes of coordinates can be composed. -/
theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]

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

/-- A unit of a cyclic quotient lifts to a unit, with no parity
assumption on the quotient modulus. -/
theorem exists_unit_lift [NeZero N] (d : m ∣ N) {u : ZMod m} (hu : IsUnit u) :
    ∃ U : ZMod N, IsUnit U ∧ ZMod.castHom d (ZMod m) U = u := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d hu.unit
  exact ⟨v.val,v.isUnit, (congrArg Units.val hv).trans hu.unit_spec⟩

end Research.Modulus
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

@[simp] lemma step_zero (b : ZMod M) : step 0 b = 2*b := by simp [step,two_mul]

end
end FormalCenters
end

section -- FormalReduction.Gaps
namespace Research.Modulus
open Finset

variable {N : ℕ} [NeZero N] {A E : Finset (ZMod N)} {g : ZMod N}

/-- The subgroup coordinate is measured after subtracting one g for
every exterior label. -/
def extMark (g : ZMod N) (S : Finset (ZMod N)) : ZMod N := S.val.sum - S.card • g

theorem exterior_mark_injective (hv : Valid A) (hg : g ∈ A)
    (hE : E ⊆ A) (avoid : g ∉ E) :
    Function.Injective (fun S : ↥E.powerset => extMark g S.val) := by
  have sub : E ⊆ A.erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => avoid (h ▸ hx),hE hx⟩
  intro S T e
  apply Subtype.ext
  exact Witness.anchored_sum_injective hv hg (mem_powerset.mpr ((mem_powerset.mp S.prop).trans sub))
    (mem_powerset.mpr ((mem_powerset.mp T.prop).trans sub)) e

end Research.Modulus
end

section -- FormalReduction.Deletion
namespace Research.Modulus.Deletion
open Finset

variable {X : Type*} [DecidableEq X] {E : Finset X}

omit [DecidableEq X] in
theorem subset (S : Cube E) : S.val ⊆ E := mem_powerset.mp S.prop

def drop (S : Cube E) (i : X) : Cube E :=
  ⟨S.val.erase i,mem_powerset.mpr ((erase_subset _ _).trans (subset S))⟩

def removed (f : Cube E → Cube E) (S : Cube E) := S.val \ (f S).val
def added (f : Cube E → Cube E) (S : Cube E) := (f S).val \ S.val
def p (f : Cube E → Cube E) (S : Cube E) := (removed f S).card
def gain (f : Cube E → Cube E) (S : Cube E) : ℤ :=
  ((f S).val.card : ℤ) - S.val.card

theorem added_card (f : Cube E → Cube E) (S : Cube E) :
    ((added f S).card : ℤ) = p f S + gain f S := by
  have a := card_sdiff_add_card_inter S.val (f S).val
  have b := card_sdiff_add_card_inter (f S).val S.val
  rw [inter_comm] at b
  unfold added p removed gain
  omega

def receivers (f : Cube E → Cube E) (S : Cube E) :=
  (removed f S).image (drop S)

def senders (f : Cube E → Cube E) (active : Finset (Cube E)) (R : Cube E) :=
  active.filter fun S => R ∈ receivers f S

variable {f : Cube E → Cube E} {S T R : Cube E} {i j : X}

theorem drop_inj (S : Cube E) : Set.InjOn (drop S) ↑S.val := by
  intro i hi j hj e
  have eq : S.val.erase i = S.val.erase j := congrArg Subtype.val e
  by_contra ne
  exact notMem_erase i S.val (eq.symm ▸ (mem_erase.mpr ⟨ne,hi⟩))

theorem receivers_card (f : Cube E → Cube E) (S : Cube E) :
    (receivers f S).card = p f S := by
  exact card_image_of_injOn (fun _ hx _ hy =>
    drop_inj S (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)

/-- The data of a sender over a fixed receiver. The sender
is recovered by inserting its private index. -/
structure Sends (f : Cube E → Cube E) (R S : Cube E) (i : X) : Prop where
  outside : i ∉ R.val
  source : S.val = insert i R.val
  absent : i ∉ (f S).val

theorem Sends.idx (h : Sends f R S i) : i ∈ S.val := by rw [h.source]; simp
theorem Sends.mem (h : Sends f R S i) : i ∈ E := subset S h.idx
theorem Sends.deleted (h : Sends f R S i) : i ∈ removed f S :=
  mem_sdiff.mpr ⟨h.idx,h.absent⟩

theorem Sends.size (h : Sends f R S i) : S.val.card = R.val.card + 1 := by
  rw [h.source,card_insert_of_notMem h.outside]
theorem Sends.eq (h : Sends f R S i) : S.val.val = i ::ₘ R.val.val := by
  rw [h.source,insert_val_of_notMem h.outside]

theorem Sends.ne (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) : i ≠ j := by
  rintro rfl
  exact ne (Subtype.ext (h.source.trans h'.source.symm))

theorem Sends.other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) :
    j ∉ S.val := by
  rw [h.source]
  simp [h'.outside,Ne.symm (h.ne h' ne)]

theorem sends_iff : R ∈ receivers f S ↔ ∃ i, Sends f R S i := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    exact ⟨i,notMem_erase _ _,(insert_erase hin).symm,hout⟩
  · rintro ⟨i,h⟩
    refine mem_image.mpr ⟨i,h.deleted,Subtype.ext ?_⟩
    change S.val.erase i = R.val
    rw [h.source,erase_insert h.outside]

/-- Every index in a family of siblings is distinct. -/
theorem sibling_indices {D : Finset (Cube E)}
    [Nonempty X] (family : ∀ S ∈ D, R ∈ receivers f S) :
    ∃ index : Cube E → X, (∀ S ∈ D, Sends f R S (index S)) ∧ Set.InjOn index ↑D := by
  classical
  choose! index hi using (fun S h => sends_iff.mp (family S h))
  refine ⟨index,hi,?_⟩
  intro S hs T ht e
  by_contra ne
  exact (hi S hs).ne (hi T ht) ne e

/-- Distinct forced sibling indices bound the number of additions. -/
theorem sibling_bound {D : Finset (Cube E)} {F : Finset (Cube E)}
    (indices : Cube E → X)
    (send : ∀ S ∈ D, Sends f R S (indices S))
    (inj : Set.InjOn indices ↑D) (hs : S ∈ D)
    (part : F ⊆ D) (forces : ∀ T ∈ F, S ≠ T → indices T ∈ (f S).val) :
    (F.card : ℤ) - 1 ≤ p f S + gain f S := by
  have sub : (F.erase S).image indices ⊆ added f S := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    exact mem_sdiff.mpr ⟨forces T mem ne.symm,
      (send S hs).other (send T (part mem)) ne.symm⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (inj.mono (show (↑(F.erase S) : Set (Cube E)) ⊆ ↑D from
    fun _ h => part (mem_of_mem_erase h)))] at le
  have bound : F.card ≤ (F.erase S).card + 1 := by
    by_cases h : S ∈ F
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  rw [← added_card]
  omega

/-- The sum of incoming weights is exactly the total sent. -/
theorem transfer (f : Cube E → Cube E) (D : Finset (Cube E)) (w : Cube E → ℚ)
    (pos : ∀ S ∈ D, 0 < p f S) :
    (∑ R, ∑ S ∈ senders f D R, w S / (p f S : ℚ)) = ∑ S ∈ D, w S := by
  simp only [senders,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S h
  rw [sum_ite_mem,univ_inter,sum_const,receivers_card,nsmul_eq_mul]
  have ne : (p f S : ℚ) ≠ 0 := by exact_mod_cast (pos S h).ne'
  field_simp

end Research.Modulus.Deletion
end

section -- FormalReduction.Terminal
namespace Research.Modulus
open Finset

variable {N m : ℕ}

/-- The sum of a union of affine doubling cycles is its size times
the center. This identity does not require the center to vanish. -/
theorem affine_cycle_sum {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D) :
    D.val.sum = D.card • c := by
  let f := fun x => x+x-c
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [show D.image f = D from cycle])
  have e := congrArg (fun Z : Finset (ZMod N) => ∑ x ∈ Z, x) (show D.image f = D from cycle)
  rw [sum_image inj] at e
  simp only [f, sum_sub_distrib, sum_add_distrib, sum_const] at e
  have val : D.val.sum = ∑ x ∈ D, x := by
    change _ = (D.val.map id).sum
    rw [Multiset.map_id]
  rw [val]
  exact add_left_cancel (sub_eq_iff_eq_add.mp e)

end Research.Modulus
end

section -- FormalReduction.Kept
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {x : ZMod N}

structure Stable (A C : Finset (ZMod N)) : Prop where
  valid : Valid A
  sub : C ⊆ A
  cycle : C.image (fun x => x+x) = C

theorem Stable.closed (h : Stable A C) (hx : x ∈ C) : x+x ∈ C :=
  h.cycle ▸ mem_image_of_mem (fun z => z+z) hx

theorem Stable.zero_sum (h : Stable A C) : C.val.sum = 0 := by
  have e := affine_cycle_sum (c := 0) (D := C) (by simpa using h.cycle)
  simpa only [smul_zero] using e

theorem Stable.payment (h : Stable A C) (hx : x ∈ C) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ y ∈ w, y ∈ C) ∧ w.card = k+1 ∧ w.sum = x ∧
      (k = 0 → w = {x}) ∧ (0 < k → ¬ w.Nodup) := by
  induction k generalizing x with
  | zero => exact ⟨{x},by simpa,by simp,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ C.image (fun z => z+z) by rwa [h.cycle])
    obtain ⟨w,inside,len,sum,one,many⟩ := ih hy
    refine ⟨y ::ₘ w,?_,by rw [Multiset.card_cons,len],by rw [Multiset.sum_cons,sum],by simp,?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact inside z hz
    · intro _ nd
      obtain ⟨absent,distinct⟩ := Multiset.nodup_cons.mp nd
      by_cases zero : k = 0
      · exact absent (by rw [one zero]; simp)
      · exact many (by omega) distinct

def kept (A C : Finset (ZMod N)) : Finset (Cube A) :=
  univ.filter (fun S => ¬ C ⊆ S.val)

def target (S : Cube A) : ZMod N := S.val.val.sum

variable {S T : Cube A}

theorem mem_kept : S ∈ kept A C ↔ ¬ C ⊆ S.val := by simp [kept]

theorem kept_down (hs : S ∈ kept A C) (less : T.val ⊆ S.val) : T ∈ kept A C :=
  mem_kept.mpr (fun sub => mem_kept.mp hs (sub.trans less))

theorem Stable.unique (h : Stable A C) (hs : S ∈ kept A C)
    {w : Multiset (ZMod N)} (inside : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ S.val.card) (sum : w.sum = target S) : w = S.val.val := by
  obtain ⟨z,hz,miss⟩ := not_subset.mp (mem_kept.mp hs)
  let k := S.val.card - w.card
  obtain ⟨v,pay,n,total,one,repeated⟩ := h.payment hz k
  let old := z ::ₘ S.val.val
  have nd : old.Nodup := Multiset.nodup_cons.mpr ⟨miss,S.val.nodup⟩
  have sub : old ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.sub hz
    · exact Deletion.subset S hx
  have support : ∀ x ∈ v+w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact h.sub (pay x hx)
    · exact inside x hx
  have eq := subword_eq_of_valid h.valid sub support
    (by rw [Multiset.card_add,n,Multiset.card_cons,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,sum,total,Multiset.sum_cons]; rfl)
  have zero : k = 0 := by
    by_contra! big
    have nd' : (v+w).Nodup := eq.symm ▸ nd
    exact repeated (by omega) (Multiset.nodup_add.mp nd').1
  rw [one zero,Multiset.singleton_add] at eq
  exact (Multiset.cons_inj_right z).mp eq

theorem Stable.inj (h : Stable A C) : Set.InjOn (target (A := A)) ↑(kept A C) := by
  intro S hs T ht eq
  apply Subtype.ext
  apply Finset.val_inj.mp
  rcases le_total S.val.card T.val.card with le | le
  · exact h.unique ht (fun _ hx => Deletion.subset S hx) le eq
  · exact (h.unique hs (fun _ hx => Deletion.subset T hx) le eq.symm).symm

/-- At most one mask per exterior restriction contains the whole
stable set. A stable part of size four is sufficient for the bound. -/
theorem kept_count (sub : C ⊆ A) (large : 4 ≤ C.card) :
    15 * 2^A.card ≤ 16 * (kept A C).card := by
  let bad := (univ : Finset (Cube A)) \ kept A C
  have full (S : Cube A) (hs : S ∈ bad) : C ⊆ S.val := by
    exact not_not.mp (fun h => (mem_sdiff.mp hs).2 (mem_kept.mpr h))
  have small : bad.card ≤ (A \ C).powerset.card := by
    apply card_le_card_of_injOn (fun S => S.val \ C)
    · intro S _
      exact mem_powerset.mpr (sdiff_subset_sdiff (Deletion.subset S) (Subset.refl _))
    intro S hs T ht eq
    dsimp only at eq
    exact Subtype.ext (by
      rw [← sdiff_union_of_subset (full _ hs),← sdiff_union_of_subset (full _ ht),eq])
  rw [card_powerset] at small
  have b : 16 * bad.card ≤ 2^A.card := by
    rw [← card_sdiff_add_card_eq_card sub,pow_add,mul_comm (2^(A\C).card)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) large) small
  have partition := card_sdiff_add_card_eq_card (subset_univ (kept A C))
  rw [card_univ,Fintype.card_coe,card_powerset] at partition
  change bad.card + (kept A C).card = 2^A.card at partition
  omega

end Research.Modulus.Orbit
end

section -- FormalReduction.Length
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {x b : ZMod N} {S : Cube A}

def AtLength (A : Finset (ZMod N)) (x : ZMod N) (k : ℕ) : Prop :=
  k = A.card ∨ ∃ w : Multiset (ZMod N),
    (∀ y ∈ w, y ∈ A) ∧ w.card = k ∧ w.sum = x

theorem at_cap (A : Finset (ZMod N)) (x : ZMod N) : ∃ k, AtLength A x k :=
  ⟨A.card,Or.inl rfl⟩

noncomputable def distance (A : Finset (ZMod N)) (x : ZMod N) : ℕ := by
  classical
  exact Nat.find (at_cap A x)

theorem distance_spec (A : Finset (ZMod N)) (x : ZMod N) : AtLength A x (distance A x) := by
  classical
  exact Nat.find_spec (at_cap A x)

theorem distance_le {k : ℕ} (h : AtLength A x k) : distance A x ≤ k := by
  classical
  exact Nat.find_min' (at_cap A x) h

theorem Stable.distance_eq (h : Stable A C) (hs : S ∈ kept A C) :
    distance A (target S) = S.val.card := by
  apply le_antisymm
  · exact distance_le (Or.inr ⟨S.val.val,fun _ hx => Deletion.subset S hx,rfl,rfl⟩)
  · rcases distance_spec A (target S) with e | ⟨w,inside,len,sum⟩
    · rw [e]
      exact card_le_card (Deletion.subset S)
    · by_contra! less
      have eq := h.unique hs inside (by omega) sum
      rw [eq,card_val] at len
      omega

/-- Two extra copies of a label suffice to realize this translation. -/
theorem distance_double (hb : b ∈ A) (x : ZMod N) :
    distance A (x+(b+b)) ≤ distance A x + 2 := by
  rcases distance_spec A x with top | ⟨w,inside,len,sum⟩
  · have le : distance A (x+(b+b)) ≤ A.card := distance_le (Or.inl rfl)
    omega
  · apply distance_le
    right
    refine ⟨b ::ₘ b ::ₘ w,?_,by simp [len],?_⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hb
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hb
      exact inside y hy
    · rw [Multiset.sum_cons,Multiset.sum_cons,sum]
      abel

noncomputable def increment (A : Finset (ZMod N)) (b x : ZMod N) : ℤ :=
  (distance A (x+(b+b)) : ℤ) - distance A x

theorem increment_le (hb : b ∈ A) (x : ZMod N) : increment A b x ≤ 2 := by
  have := distance_double hb x
  unfold increment
  omega

variable [NeZero N]

theorem increment_sum (A : Finset (ZMod N)) (b : ZMod N) : ∑ x, increment A b x = 0 := by
  unfold increment
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (b+b)) (fun x => (distance A x : ℤ)))

/-- The total downward drift over a partial translation is controlled
by the number of ambient points left outside its domain. -/
theorem partial_drift (hb : b ∈ A) (B : Finset (ZMod N)) :
    -2 * ((N : ℤ) - B.card) ≤ ∑ x ∈ B, increment A b x := by
  have full := sum_sdiff (f := increment A b) (subset_univ B)
  rw [increment_sum] at full
  have bound := sum_le_card_nsmul (univ \ B) (increment A b) 2
    (fun x _ => increment_le hb x)
  rw [nsmul_eq_mul,card_sdiff_of_subset (subset_univ B),card_univ,ZMod.card] at bound
  have sub := card_le_card (subset_univ B)
  rw [card_univ,ZMod.card] at sub
  rw [Nat.cast_sub sub] at bound
  linarith

end Research.Modulus.Orbit
end

section -- FormalReduction.Swaps
namespace Research.Modulus.Deletion
open Finset

variable {N : ℕ} {A E : Finset (ZMod N)}
    {f : Cube E → Cube E} {R S T U : Cube E} {i j k : ZMod N}

theorem difference (f : Cube E → Cube E) (S : Cube E) :
    (added f S).val.sum - (removed f S).val.sum =
      (f S).val.val.sum - S.val.val.sum := by
  have as_sum (F : Finset (ZMod N)) : F.val.sum = ∑ x ∈ F, x := by
    change F.val.sum = (F.val.map id).sum
    rw [Multiset.map_id]
  rw [as_sum,as_sum,as_sum,as_sum]
  exact sum_sdiff_sub_sum_sdiff

theorem Sends.added_other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hj : j ∈ (f S).val) : j ∈ added f S := mem_sdiff.mpr ⟨hj,h.other h' ne⟩

private theorem fixed_sum {M L : Finset (ZMod N)} (hi : i ∈ M) (out : i ∉ L)
    (sub : L ⊆ M) (cap : M.card ≤ L.card + 1) :
    M.val.sum = i + L.val.sum := by
  have eq := eq_of_subset_of_card_le (insert_subset hi sub)
    (by rwa [card_insert_of_notMem out])
  rw [← eq,insert_val_of_notMem out,Multiset.sum_cons]

/-- A common residual part in both directions forces equal doubles. -/
theorem no_common_swap (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (L K : Finset (ZMod N))
    (il : i ∉ L) (jl : j ∉ L) (ik : i ∉ K) (jk : j ∉ K)
    (sl : L ⊆ removed f S) (tl : L ⊆ removed f T)
    (sk : K ⊆ added f S) (tk : K ⊆ added f T)
    (ps : p f S ≤ L.card + 1) (pt : p f T ≤ L.card + 1)
    (qs : (added f S).card ≤ K.card + 1) (qt : (added f T).card ≤ K.card + 1) : False := by
  rw [← difference,← difference,
    fixed_sum (h.added_other h' ne si) jk sk qs,fixed_sum h.deleted il sl ps,
    fixed_sum (h'.added_other h ne.symm tj) ik tk qt,fixed_sum h'.deleted jl tl pt] at same
  apply h.ne h' ne
  apply inj (outside h.mem) (outside h'.mem)
  change i+i = j+j
  linear_combination -same

/-- Two singleton-deletion siblings cannot swap their labels and add
just one further common sibling index. This is also the exceptional
case for gain-one translations in a cycle. -/
theorem no_common_third (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (sk : k ∈ (f S).val) (tk : k ∈ (f T).val)
    (ps : p f S ≤ 1) (pt : p f T ≤ 1)
    (qs : (added f S).card ≤ 2) (qt : (added f T).card ≤ 2) : False := by
  apply no_common_swap inj outside h h' st same si tj ∅ {k}
    (by simp) (by simp) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (empty_subset _) (empty_subset _)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simpa) (by simpa) (by simpa) (by simpa)

end Research.Modulus.Deletion
end

section -- FormalReduction.Returns
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b i j : ZMod N} {S T R : Cube A}
    {D : Finset (Cube A)} {f : Cube A → Cube A}

structure Returns (A C : Finset (ZMod N)) (b : ZMod N)
    (D : Finset (Cube A)) (f : Cube A → Cube A) : Prop extends Stable A C where
  label : b ∈ A
  absent : b+b ∉ A
  nonzero : b+b ≠ 0
  before : D ⊆ kept A C
  after : ∀ S ∈ D, f S ∈ kept A C
  step : ∀ S ∈ D, target (f S) = target S + (b+b)
  holes : (kept A C \ D).card + (kept A C).card ≤ N

theorem Stable.returns [NeZero N] (h : Stable A C)
    (label : b ∈ A) (absent : b+b ∉ A) (nz : b+b ≠ 0) :
    ∃ (D : Finset (Cube A)) (f : Cube A → Cube A), Returns A C b D f := by
  classical
  let K := kept A C
  let B := K.image target
  let shift (S : Cube A) := target S + (b+b)
  let D := K.filter fun S => shift S ∈ B
  have before : D ⊆ K := filter_subset _ _
  have ok : ∀ S ∈ D, ∃ T ∈ K, target T = shift S :=
    fun _ hs => mem_image.mp (mem_filter.mp hs).2
  have : Nonempty (Cube A) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  choose! f after step using ok
  refine ⟨D,f,h,label,absent,nz,before,after,step,?_⟩
  have count : (K \ D).card ≤ (univ \ B).card := by
    apply card_le_card_of_injOn shift
    · intro S hs
      obtain ⟨old,no⟩ := mem_sdiff.mp hs
      exact mem_sdiff.mpr ⟨mem_univ _,fun e => no (mem_filter.mpr ⟨old,e⟩)⟩
    · intro S hs T ht eq
      exact h.inj (mem_sdiff.mp hs).1 (mem_sdiff.mp ht).1 (add_right_cancel eq)
  have size : B.card = K.card := card_image_of_injOn h.inj
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,ZMod.card,size] at total
  exact (Nat.add_le_add_right count K.card).trans total.le

theorem Returns.delta (t : Returns A C b D f) (hs : S ∈ D) :
    (f S).val.val.sum - S.val.val.sum = b+b := by
  change target (f S) - target S = b+b
  rw [t.step S hs]
  abel

theorem Returns.gain_le (t : Returns A C b D f) (hs : S ∈ D) :
    gain f S ≤ 1 := by
  by_contra! h
  unfold gain at h
  let w := b ::ₘ b ::ₘ S.val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    simp only [w,Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact t.label
    · exact t.label
    · exact Deletion.subset S hx
  have eq := t.unique (t.after S hs) inside
    (by simp only [w,Multiset.card_cons,card_val]; omega)
    (by rw [t.step S hs]; unfold w target; rw [Multiset.sum_cons,Multiset.sum_cons]; abel)
  have nd : w.Nodup := eq.symm ▸ (f S).val.nodup
  simp [w] at nd

theorem Returns.pos (t : Returns A C b D f) (hs : S ∈ D) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  have le := t.gain_le hs
  have delta := (difference f S).trans (t.delta hs)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  by_cases zero : (added f S).card = 0
  · rw [card_eq_zero.mp zero,empty_val,Multiset.sum_zero] at delta
    exact t.nonzero delta.symm
  obtain ⟨x,e⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
  have mem : x ∈ A := Deletion.subset (f S)
    (mem_sdiff.mp (show x ∈ added f S by rw [e]; simp)).1
  have eq : x = b+b := by simpa [e] using delta
  exact t.absent (eq ▸ mem)

theorem Returns.receiver_kept (t : Returns A C b D f) (hs : S ∈ D)
    (h : Sends f R S i) : R ∈ kept A C := by
  apply kept_down (t.before hs)
  rw [h.source]
  exact subset_insert _ _

/-- A defined receiver must move to strictly higher gain. -/
theorem Returns.receiver_higher (t : Returns A C b D f) (hs : S ∈ D)
    (hr : R ∈ D) (h : Sends f R S i) : gain f S < gain f R := by
  by_contra! le
  let w := i ::ₘ (f R).val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset (f R) hx
  have len : w.card ≤ (f S).val.card := by
    unfold gain at le
    rw [h.size] at le
    simp only [w,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = target (f S) := by
    rw [t.step S hs,show w.sum = i + target (f R) from Multiset.sum_cons ..,t.step R hr]
    unfold target
    rw [h.eq,Multiset.sum_cons]
    abel
  have eq := t.unique (t.after S hs) inside len sum
  exact h.absent (show i ∈ (f S).val.val by rw [← eq]; exact Multiset.mem_cons_self ..)

/-- Both gain and displacement agree. An extra sibling index is
therefore forced by the equal-length word comparison, regardless
of whether the enlarged mask is kept. -/
theorem Returns.sibling (t : Returns A C b D f)
    (hs : S ∈ D) (ht : T ∈ D) (h : Sends f R S i) (h' : Sends f R T j)
    (ne : S ≠ T) (same : gain f S = gain f T) : j ∈ (f S).val := by
  by_contra no
  let v := j ::ₘ (f S).val.val
  let w := i ::ₘ (f T).val.val
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨no,(f S).val.nodup⟩)).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h'.mem
    · exact Deletion.subset _ hx
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset _ hx
  have len : w.card = v.card := by
    unfold gain at same
    rw [h.size,h'.size] at same
    simp only [w,v,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = v.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons]
    change i + target (f T) = j + target (f S)
    rw [t.step T ht,t.step S hs]
    unfold target
    rw [h.eq,h'.eq,Multiset.sum_cons,Multiset.sum_cons]
    abel
  have eq := subword_eq_of_valid t.valid sub inside len sum
  have mem : i ∈ v := by rw [← eq]; exact Multiset.mem_cons_self ..
  exact h.absent ((Multiset.mem_cons.mp mem).resolve_left (h.ne h' ne))

theorem Returns.drift [NeZero N] (t : Returns A C b D f) :
    -2 * ((N : ℤ)-D.card) ≤ ∑ S ∈ D, gain f S := by
  have inj := t.inj.mono (show (↑D : Set (Cube A)) ⊆ ↑(kept A C) from fun _ hs => t.before hs)
  have le := partial_drift t.label (D.image target)
  rw [sum_image inj,card_image_of_injOn inj] at le
  apply le.trans
  apply le_of_eq
  apply sum_congr rfl
  intro S hs
  rw [increment,← t.step S hs,t.distance_eq (t.after _ hs),t.distance_eq (t.before hs)]
  rfl

end Research.Modulus.Orbit
end

section -- FormalReduction.LocalFees
namespace Research.Modulus
open Finset

/-- A common counting cap on weighted reciprocals. The number n
may exceed the actual size of the family. -/
theorem reciprocal_cap {I : Type*} (D : Finset I) (w p : I → ℕ) {n C : ℕ}
    (size : D.card ≤ n) (pos : ∀ i ∈ D, 0 < p i)
    (bound : ∀ i ∈ D, n * w i ≤ C * p i) :
    (∑ i ∈ D, (w i : ℚ) / p i) ≤ (C : ℚ) := by
  by_cases zero : n = 0
  · have eq : D = ∅ := card_eq_zero.mp (by omega)
    simp [eq]
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
  have item (i : I) (hi : i ∈ D) : (w i : ℚ) / p i ≤ C / (n : ℚ) := by
    have hp : (0 : ℚ) < p i := by exact_mod_cast pos i hi
    apply (div_le_div_iff₀ hp hn).mpr
    rw [mul_comm (w i : ℚ)]
    exact_mod_cast bound i hi
  refine (sum_le_card_nsmul D _ _ item).trans ?_
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hn,mul_comm (C : ℚ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

namespace Path
open Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

end Path
end Research.Modulus
end

section -- FormalReduction.CycleFees
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {S T U R : Cube A}
    {D F : Finset (Cube A)} {f : Cube A → Cube A} {e : ℤ}

def level (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) :=
  D.filter fun S => gain f S = e

def Linked (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) (R S : Cube A) : Prop :=
  S ∈ D ∧ gain f S = e ∧ R ∈ receivers f S

theorem sender_linked (h : S ∈ senders f (level f D e) R) : Linked f D e R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp h
  obtain ⟨hs,he⟩ := mem_filter.mp mem
  exact ⟨hs,he,send⟩

theorem Returns.sender_count (t : Returns A C b D f)
    (group : ∀ S ∈ F, Linked f D e R S) (hs : S ∈ F) : F.card ≤ p f S + 2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices (fun _ hx => (group _ hx).2.2)
  have bound := sibling_bound index h inj hs (Subset.refl _) (by
    intro T ht ne
    exact t.sibling (group S hs).1 (group T ht).1 (h S hs) (h T ht) ne
      ((group S hs).2.1.trans (group T ht).2.1.symm))
  have := t.gain_le (group S hs).1
  omega

/-- Two of three siblings cannot both delete only their own
index. Their two forced additions would give a common swap. -/
theorem Returns.three_count (t : Returns A C b D f) (inj : DoubleInj A)
    (hs : Linked f D e R S) (ht : Linked f D e R T) (hu : Linked f D e R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (small : p f S ≤ p f T) : 2 ≤ p f T := by
  by_contra! h
  obtain ⟨i,hi⟩ := sends_iff.mp hs.2.2
  obtain ⟨j,hj⟩ := sends_iff.mp ht.2.2
  obtain ⟨k,hk⟩ := sends_iff.mp hu.2.2
  have si := t.sibling hs.1 ht.1 hi hj st (hs.2.1.trans ht.2.1.symm)
  have tj := t.sibling ht.1 hs.1 hj hi st.symm (ht.2.1.trans hs.2.1.symm)
  have sk := t.sibling hs.1 hu.1 hi hk su (hs.2.1.trans hu.2.1.symm)
  have tk := t.sibling ht.1 hu.1 hj hk tu (ht.2.1.trans hu.2.1.symm)
  have ps := added_card f S
  have pt := added_card f T
  have gs := t.gain_le hs.1
  have gt := t.gain_le ht.1
  exact no_common_third inj (Subset.refl _) hi hj hk st su tu
    ((t.delta hs.1).trans (t.delta ht.1).symm) si tj sk tk
    (by omega) (by omega) (by omega) (by omega)

theorem Returns.group_fee (t : Returns A C b D f) (inj : DoubleInj A)
    (group : ∀ S ∈ F, Linked f D e R S) :
    (∑ S ∈ F, (1 : ℚ) / p f S) ≤ 2 := by
  by_cases three : F.card = 3
  · obtain ⟨S,hs,small⟩ := exists_min_image F (p f) (card_pos.mp (by omega))
    have rest := card_erase_add_one hs
    obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (F.erase S).card = 2 by omega)
    have mt : T ∈ F.erase S := by rw [eq]; simp
    have mu : U ∈ F.erase S := by rw [eq]; simp
    obtain ⟨ts,ht⟩ := mem_erase.mp mt
    obtain ⟨us,hu⟩ := mem_erase.mp mu
    have ps : 1 ≤ p f S := t.pos (group _ hs).1
    have pt := t.three_count inj (group _ hs) (group _ ht) (group _ hu)
      ts.symm us.symm tu (small _ ht)
    have pu := t.three_count inj (group _ hs) (group _ hu) (group _ ht)
      us.symm ts.symm tu.symm (small _ hu)
    have first : (1 : ℚ) / p f S ≤ 1 :=
      div_le_self (by norm_num) (by exact_mod_cast ps)
    have second : (1 : ℚ) / p f T ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pt)
    have third : (1 : ℚ) / p f U ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pu)
    rw [← sum_erase_add _ _ hs,eq,sum_pair tu]
    linarith
  have bound (S) (hs : S ∈ F) : F.card * 1 ≤ 2 * p f S := by
    have := t.sender_count group hs
    have := t.pos (group _ hs).1
    omega
  simpa using reciprocal_cap F (fun _ => 1) (p f) le_rfl
    (fun _ hs => t.pos (group _ hs).1) bound

theorem Returns.level_bound (t : Returns A C b D f) (inj : DoubleInj A)
    (e : ℤ) (B : Finset (Cube A))
    (cover : ∀ R S, Linked f D e R S → R ∈ B) :
    (level f D e).card ≤ 2 * B.card := by
  have le : (∑ R, ∑ S ∈ senders f (level f D e) R, (1 : ℚ) / p f S) ≤
      ∑ R, if R ∈ B then (2 : ℚ) else 0 := by
    apply sum_le_sum
    intro R _
    split
    · exact t.group_fee inj (fun _ hs => sender_linked hs)
    · rename_i h
      have empty : senders f (level f D e) R = ∅ := by
        exact eq_empty_of_forall_notMem (fun S hs => h (cover R S (sender_linked hs)))
      rw [empty,sum_empty]
  rw [transfer f (level f D e) (fun _ => (1 : ℚ)) (fun _ hs => t.pos (mem_filter.mp hs).1),
    sum_ite_mem,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm] at le
  exact_mod_cast le

theorem Returns.level_one (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 1).card ≤ 2 * (kept A C \ D).card := by
  apply t.level_bound inj
  intro R S h
  obtain ⟨i,send⟩ := sends_iff.mp h.2.2
  refine mem_sdiff.mpr ⟨t.receiver_kept h.1 send,fun hr => ?_⟩
  have higher := t.receiver_higher h.1 hr send
  have := t.gain_le hr
  rw [h.2.1] at higher
  omega

theorem Returns.level_zero (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 0).card ≤ 6 * (kept A C \ D).card := by
  let B := (kept A C \ D) ∪ level f D 1
  have le : (level f D 0).card ≤ 2 * B.card := by
    apply t.level_bound inj
    intro R S h
    obtain ⟨i,send⟩ := sends_iff.mp h.2.2
    by_cases hr : R ∈ D
    · have higher := t.receiver_higher h.1 hr send
      have := t.gain_le hr
      rw [h.2.1] at higher
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hr,by omega⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨t.receiver_kept h.1 send,hr⟩))
  have count : B.card ≤ (kept A C \ D).card + (level f D 1).card := card_union_le _ _
  have := t.level_one inj
  omega

end Research.Modulus.Orbit
end

section -- FormalReduction.Closure
namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {D : Finset (Cube A)} {f : Cube A → Cube A}

namespace Orbit

theorem Returns.gain_total (t : Returns A C b D f) :
    (∑ S ∈ D, gain f S) + D.card ≤
      2 * ((level f D 1).card : ℤ) + (level f D 0).card := by
  have item (S) (hs : S ∈ D) : gain f S + 1 ≤
      (if gain f S = 1 then 2 else 0) + (if gain f S = 0 then 1 else 0) := by
    have := t.gain_le hs
    split_ifs <;> omega
  have bound := sum_le_sum item
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at bound
  unfold level
  rw [mul_comm (2 : ℤ)]
  exact bound

theorem Returns.density [NeZero N] (t : Returns A C b D f) (inj : DoubleInj A) :
    16 * (kept A C).card ≤ 15 * N := by
  have holes := t.holes
  have partition := card_sdiff_add_card_eq_card t.before
  have one := t.level_one inj
  have zero := t.level_zero inj
  have drift := t.drift
  have total := t.gain_total
  omega

theorem Stable.closure [NeZero N] (h : Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    ∀ x ∈ A, x+x ∈ A ∨ x+x = 0 := by
  intro x hx
  by_contra! no
  obtain ⟨D,f,t⟩ := h.returns hx no.1 no.2
  have le := t.density inj
  have ge := kept_count h.sub large
  omega

end Orbit

end Research.Modulus
end

section -- FormalReduction.Outside
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C D : Finset (ZMod N)}
    {t x : ZMod N}

/-- Every nonempty zero-sum subset must contain the entire cycle. -/
theorem Stable.forces_cycle (h : Stable A C) (sub : D ⊆ A)
    (nonempty : D.Nonempty) (zero : D.val.sum = 0) : C ⊆ D := by
  by_contra miss
  let S : Cube A := ⟨D,mem_powerset.mpr sub⟩
  have kept : S ∈ kept A C := mem_kept.mpr miss
  have same := h.unique kept (w := 0) (by simp) (by simp) (by rw [Multiset.sum_zero]; exact zero.symm)
  obtain ⟨y,hy⟩ := nonempty
  have : y ∈ (0 : Multiset (ZMod N)) := same.symm ▸ (show y ∈ S.val.val from hy)
  simp at this

theorem Stable.no_zero (h : Stable A C) (large : 2 ≤ C.card) : (0 : ZMod N) ∉ A := by
  intro zero
  have e := h.forces_cycle (D := {0}) (singleton_subset_iff.mpr zero)
    (singleton_nonempty _) (by simp)
  have := card_le_card e
  rw [card_singleton] at this
  omega

/-- A nonempty stable subsystem must contain the whole stable part. -/
theorem Stable.forces_stable (h : Stable A C) (inj : DoubleInj A)
    (sub : D ⊆ A) (nonempty : D.Nonempty) (closed : ∀ y ∈ D, y+y ∈ D) :
    C ⊆ D := by
  have cycle : D.image (fun y => y+y) = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact closed _ hz
    · rw [card_image_of_injOn (inj.mono (show (↑D : Set (ZMod N)) ⊆ ↑A from
        fun _ hx => sub hx))]
  exact h.forces_cycle sub nonempty (Stable.zero_sum ⟨h.valid,sub,cycle⟩)

/-- An even-length cycle could be replaced by copies of the
involution. -/
theorem Stable.odd (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) : Odd C.card := by
  by_contra notOdd
  have even := Nat.not_odd_iff_even.mp notOdd
  let w := Multiset.replicate C.card t
  have inside : ∀ y ∈ w, y ∈ A := fun _ hy => (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have zero : w.sum = 0 := by
    obtain ⟨k,e⟩ := even
    rw [Multiset.sum_replicate,e,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp [w]) (zero.trans h.zero_sum.symm)
  have nd : w.Nodup := same.symm ▸ C.nodup
  have count := Multiset.nodup_iff_count_le_one.mp nd t
  have : C.card ≤ 1 := by simpa [w] using count
  omega

/-- A predecessor of the involution would permit a replacement
of the cycle by pairs of involutions and a final split. -/
theorem Stable.no_predecessor (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) (hx : x ∈ A) (step : x+x = t) : False := by
  obtain ⟨k,hk⟩ := h.odd large ht order
  let w := x ::ₘ x ::ₘ Multiset.replicate (C.card-2) t
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    simp only [w,Multiset.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact hx
    · exact hx
    · exact (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have sum : w.sum = C.val.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_replicate,← add_assoc,step,h.zero_sum,
      add_comm,← succ_nsmul,show C.card-2+1 = k+k by omega,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp only [w,Multiset.card_cons,Multiset.card_replicate,card_val]; omega) sum
  have nd : w.Nodup := same.symm ▸ C.nodup
  simp [w] at nd

/-- With closure, every outside label is the involution. If any
other outsider existed, the non-involution outsiders would form
a nonempty stable set disjoint from the cycle. -/
theorem Stable.outsider (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0)
    (hx : x ∈ A) (out : x ∉ C) : x+x = 0 := by
  by_contra nz
  let D := (A \ C).filter (fun z => z+z ≠ 0)
  have sub : D ⊆ A := (filter_subset _ _).trans sdiff_subset
  have mem : x ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,out⟩,nz⟩
  have more : ∀ y ∈ D, y+y ∈ D := by
    intro y hy
    obtain ⟨diff,nonzero⟩ := mem_filter.mp hy
    obtain ⟨inA,no⟩ := mem_sdiff.mp diff
    have step := (closed y inA).resolve_right nonzero
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨step,?_⟩,?_⟩
    · intro yes
      obtain ⟨z,hz,eq⟩ := mem_image.mp (show y+y ∈ C.image (fun z => z+z) by rwa [h.cycle])
      exact no ((inj (h.sub hz) inA eq) ▸ hz)
    · exact fun order => h.no_predecessor large step order inA rfl
  have covers := h.forces_stable inj sub ⟨x,mem⟩ more
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < C.card)
  exact (mem_sdiff.mp (mem_filter.mp (covers hy)).1).2 hy

theorem Stable.shape (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0) :
    A = C ∨ ∃ t : ZMod N, t ∉ C ∧ t ≠ 0 ∧ t+t = 0 ∧ A = insert t C ∧ Odd C.card := by
  by_cases sub : A ⊆ C
  · exact Or.inl (Subset.antisymm sub h.sub)
  obtain ⟨t,ht,out⟩ := not_subset.mp sub
  have order := h.outsider large inj closed ht out
  have nz : t ≠ 0 := fun e => h.no_zero large (e ▸ ht)
  refine Or.inr ⟨t,out,nz,order,Subset.antisymm ?_ (insert_subset ht h.sub),h.odd large ht order⟩
  intro y hy
  by_cases inside : y ∈ C
  · exact mem_insert_of_mem inside
  have eq := inj hy ht ((h.outsider large inj closed hy inside).trans order.symm)
  exact mem_insert.mpr (Or.inl eq)

end Research.Modulus.Orbit
end

section -- FormalReduction.Order
namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {g : ZMod N}

namespace Orbit

def iterate (g : ZMod N) (k : ℕ) := (2 : ZMod N)^k * g

@[simp] theorem iterate_zero (g : ZMod N) : iterate g 0 = g := by simp [iterate]

theorem iterate_step (g : ZMod N) (k : ℕ) :
    iterate g (k+1) = iterate g k + iterate g k := by
  rw [iterate,pow_succ',mul_assoc,two_mul]
  rfl

theorem iterate_add (g : ZMod N) (k j : ℕ) :
    iterate g (k+j) = iterate (iterate g j) k := by
  simp [iterate,pow_add,mul_assoc]

theorem Stable.iter_mem (h : Stable A C) (hg : g ∈ C) (k : ℕ) : iterate g k ∈ C := by
  induction k with
  | zero => rwa [iterate_zero]
  | succ k ih => rw [iterate_step]; exact h.closed ih

theorem Stable.iter_inj (h : Stable A C) (inj : DoubleInj A) (k : ℕ) :
    Set.InjOn (fun x : ZMod N => iterate x k) ↑C := by
  intro x hx y hy eq
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    apply ih
    apply inj (h.sub (h.iter_mem hx k)) (h.sub (h.iter_mem hy k))
    change iterate x k + iterate x k = iterate y k + iterate y k
    rwa [← iterate_step,← iterate_step]

theorem Stable.period_exists (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
  have maps : Set.MapsTo (iterate g) ↑(range (C.card+1)) ↑C :=
    fun k _ => h.iter_mem hg k
  obtain ⟨i,hi,j,hj,diff,eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by rw [card_range]; omega) maps
  have reduce (u v : ℕ) (lt : u < v) (hv : v ∈ range (C.card+1))
      (same : iterate g u = iterate g v) :
      ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
    have := mem_range.mp hv
    refine ⟨v-u,by omega,by omega,h.iter_inj inj u (h.iter_mem hg _) hg ?_⟩
    change iterate (iterate g (v-u)) u = iterate g u
    rw [← iterate_add,Nat.add_sub_of_le lt.le,same]
  rcases lt_or_gt_of_ne diff with lt | lt
  · exact reduce i j lt hj eq
  · exact reduce j i lt hi eq.symm

/-- The first return already has length exactly the size of C,
since any shorter orbit would be a proper stable subset. -/
theorem Stable.orbit (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    iterate g C.card = g ∧ (range C.card).image (iterate g) = C := by
  obtain ⟨k,pos,le,eq⟩ := h.period_exists inj hg
  let D := (range k).image (iterate g)
  have sub : D ⊆ C := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.iter_mem hg _
  have mem : g ∈ D := mem_image.mpr ⟨0,mem_range.mpr pos,iterate_zero _⟩
  have closed (x) (hx : x ∈ D) : x+x ∈ D := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← iterate_step]
    have := mem_range.mp hi
    by_cases last : i+1 = k
    · rwa [last,eq]
    exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have covers := h.forces_stable inj (sub.trans h.sub) ⟨g,mem⟩ closed
  have size : C.card ≤ k := (card_le_card covers).trans
    (card_image_le.trans (card_range _).le)
  rw [le_antisymm size le]
  exact ⟨eq,Subset.antisymm sub covers⟩

end Orbit

/-- Anchored lower bound in the generated subgroup, with no
assumption that this subgroup is the ambient group. -/
theorem anchored_order_floor [NeZero N] (hv : Valid A) (hg : g ∈ C)
    (sub : C ⊆ A) (contained : ∀ x ∈ C, x ∈ AddSubgroup.zmultiples g) :
    2^(C.card-1) ≤ addOrderOf g := by
  classical
  let H := AddSubgroup.zmultiples g
  let K := C.erase g
  have less : K ⊆ A.erase g := erase_subset_erase _ sub
  have inside (S : Cube K) : extMark g S.val ∈ H := by
    apply H.sub_mem
    · exact H.multiset_sum_mem _ (fun x hx =>
        contained x (mem_of_mem_erase (Deletion.subset S hx)))
    · exact H.nsmul_mem (AddSubgroup.mem_zmultiples g) _
  let f (S : Cube K) : H := ⟨_,inside S⟩
  have inj : Function.Injective f := by
    intro S T eq
    exact exterior_mark_injective hv (sub hg) ((erase_subset g C).trans sub)
      (notMem_erase _ _) (congrArg Subtype.val eq)
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,card_powerset,show K.card = C.card-1 from card_erase_of_mem hg,
    Fintype.card_zmultiples] at count
  exact count

namespace Orbit

theorem Stable.order [NeZero N] (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    addOrderOf g + 1 = 2^C.card := by
  obtain ⟨period,orbit⟩ := h.orbit inj hg
  have contained (x) (hx : x ∈ C) : x ∈ AddSubgroup.zmultiples g := by
    rw [← orbit] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have mem := (AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples g) (2^i)
    simpa [nsmul_eq_mul,iterate] using mem
  have floor := anchored_order_floor h.valid hg h.sub contained
  have pos := card_pos.mpr (show C.Nonempty from ⟨g,hg⟩)
  have pow : 2^C.card = 2^(C.card-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  have dvd : addOrderOf g ∣ 2^C.card-1 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul,Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,sub_mul,one_mul,sub_eq_zero]
    exact period
  have nn := Nat.one_le_pow (C.card-1) 2 (by decide)
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd (by omega)
  omega

end Orbit
end Research.Modulus
end

section -- FormalReduction.BinaryLift
namespace Research.Modulus
open Finset

variable {N m r j : ℕ}

theorem mem_binaryCoins {x : ZMod N} :
    x ∈ binaryCoins r N ↔ ∃ i < r, (2 : ZMod N)^i = x := by
  simp [binaryCoins,mem_image]

/-- A closed board containing a unit contains its entire binary
path. At large modulus the first n labels already have full cardinality. -/
theorem affine_binary_of_unit_closed {A : Finset (ZMod N)}
    (large : 2^(r-1) ≤ N) (size : A.card = r)
    (unit : ∃ x ∈ A, IsUnit x)
    (closed : ∀ x ∈ A, x+x ∈ A) :
    AffineEquivalent (binaryCoins r N) A := by
  obtain ⟨u,hu,unit⟩ := unit
  have iter (i : ℕ) : u*2^i ∈ A := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, mul_two]
      exact closed _ ih
  refine ⟨u,0,unit,?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_binaryCoins.mp hx
    simpa using iter i
  · rw [card_image_of_injective _ (affine_injective unit 0), binaryCoins_card_of_large large,size]

end Research.Modulus
end

section -- FormalReduction.Deficit
namespace Research.Modulus
open Finset

variable {N m n r j : ℕ}

theorem large_binary_modulus (eq : N + 2^j = 2^n) (hj : j < n) :
    2^(n-1) ≤ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  rw [pow_succ] at eq
  have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ r by omega)
  omega

end Research.Modulus
end

section -- FormalReduction.Generators
namespace Research.Modulus
open Finset

variable {N m : ℕ}

theorem gcd_of_order [NeZero N] {g : ZMod N} {d : ℕ}
    (eq : N = d * addOrderOf g) : N.gcd g.val = d := by
  have product := Nat.div_mul_cancel (Nat.gcd_dvd_left N g.val)
  rw [← ZMod.addOrderOf_coe _ (NeZero.ne N),ZMod.natCast_zmod_val] at product
  have pos : 0 < addOrderOf g := by
    have := NeZero.pos N
    by_contra! h
    rw [show addOrderOf g = 0 by omega,mul_zero] at eq
    omega
  exact Nat.mul_left_cancel pos (product.trans (eq.trans (Nat.mul_comm ..)))

theorem unit_of_order [NeZero N] {g : ZMod N} (eq : addOrderOf g = N) :
    IsUnit g := by
  have gcd := gcd_of_order (g := g) (d := 1) (by rw [one_mul,eq])
  have unit := (ZMod.isUnit_iff_coprime g.val N).mpr
    (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,gcd]))
  rwa [ZMod.natCast_zmod_val] at unit

theorem twice_unit_of_order [NeZero m] {g : ZMod (2*m)}
    (eq : addOrderOf g = m) : ∃ u : ZMod (2*m), IsUnit u ∧ 2*u = g := by
  have gcd := gcd_of_order (g := g) (d := 2) (by rw [eq])
  have div := Nat.gcd_dvd_right (2*m) g.val
  rw [gcd] at div
  obtain ⟨k,hk⟩ := div
  rw [hk,Nat.gcd_mul_left] at gcd
  have cop : m.gcd k = 1 := Nat.mul_left_cancel (by decide : 0 < 2)
    (gcd.trans (by simp))
  have small : IsUnit (k : ZMod m) :=
    (ZMod.isUnit_iff_coprime k m).mpr (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,cop]))
  obtain ⟨u,hu,proj⟩ := exists_unit_lift (dvd_mul_left m 2) small
  have same : foldMap m u = foldMap m (k : ZMod (2*m)) := by rw [map_natCast]; exact proj
  refine ⟨u,hu,?_⟩
  rw [two_mul u,(foldMap_eq_iff ..).mp same,← Nat.cast_add,← two_mul k,← hk,ZMod.natCast_zmod_val]

theorem unit_fixes_half [NeZero m] {u : ZMod (2*m)} (unit : IsUnit u) :
    u * (m : ZMod (2*m)) = m := by
  apply (foldMap_kernel _ (by rw [map_mul,map_natCast,ZMod.natCast_self,mul_zero])).resolve_left
  intro zero
  exact half_ne_zero (unit.mul_right_injective (zero.trans (mul_zero _).symm))

namespace Orbit

variable [NeZero N] {A C : Finset (ZMod N)} {g t : ZMod N}

theorem order_divides (g : ZMod N) : addOrderOf g ∣ N := by
  have h := addOrderOf_dvd_card (x := g)
  rwa [ZMod.card] at h

theorem Stable.binary (h : Stable A A) (inj : DoubleInj A)
    (hg : g ∈ A) (short : N < 2^A.card) :
    N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N) := by
  have ord := h.order inj hg
  have hn := NeZero.pos N
  have eq := Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) (order_divides g) (by omega)
  have size := card_pos.mpr (show A.Nonempty from ⟨g,hg⟩)
  have large := large_binary_modulus (N := N) (j := 0) (n := A.card) (by rw [pow_zero]; omega) size
  exact ⟨by omega,(affine_binary_of_unit_closed large rfl
    ⟨g,hg,unit_of_order eq.symm⟩ (fun _ hx => h.closed hx)).symm⟩

theorem modulus_with_involution {p : ℕ} (size : 2 ≤ p) (ord : addOrderOf g + 1 = 2^p)
    (nz : t ≠ 0) (order : t+t = 0) (short : N < 2^(p+1)) :
    ∃ m : ℕ, addOrderOf g = m ∧ N = 2*m := by
  have half := double_collision (x := t) (y := 0) (by simpa) nz
  rw [sub_zero] at half
  have dp : 2 ∣ N := ⟨t.val,half.symm⟩
  have odd : Odd (addOrderOf g) := by
    have eq : 2^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    exact ⟨2^(p-1)-1,by omega⟩
  have dvd := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd dp (order_divides g)
  have floor := Nat.pow_le_pow_right (by decide : 0 < 2) size
  rw [pow_succ] at short
  exact ⟨addOrderOf g,rfl,Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) dvd (by omega)⟩

theorem Stable.even_normalization [NeZero m]
    {A C : Finset (ZMod (2*m))} {g : ZMod (2*m)}
    (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) (ord : addOrderOf g = m)
    (full : A = insert (m : ZMod (2*m)) C) :
    AffineEquivalent A (insert (m : ZMod (2*m)) (evenCycle C.card (2*m))) := by
  obtain ⟨u,unit,mult⟩ := twice_unit_of_order ord
  have e : (evenCycle C.card (2*m)).image (fun x => u*x+0) = C := by
    have orbit := (h.orbit inj hg).2
    rw [evenCycle,binaryCoins,image_image,image_image]
    apply Eq.trans _ orbit
    congr 1
    funext k
    simp only [Function.comp_apply,iterate,← mult]
    ring
  apply AffineEquivalent.symm
  refine ⟨u,0,unit,?_⟩
  rw [image_insert,e,add_zero,unit_fixes_half unit]
  exact full.symm

theorem Stable.even (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (hg : g ∈ C) (short : N < 2^A.card)
    (out : t ∉ C) (nz : t ≠ 0) (order : t+t = 0) (eq : A = insert t C)
    (odd : Odd C.card) : EvenException A := by
  have size : A.card = C.card+1 := by rw [eq,card_insert_of_notMem out]
  rw [size] at short
  have ord := h.order inj hg
  obtain ⟨m,hm,mod⟩ := modulus_with_involution large ord nz order short
  subst N
  have : NeZero m := ⟨by have := NeZero.pos (2*m); omega⟩
  have half : t = (m : ZMod (2*m)) :=
    (foldMap_kernel _ ((foldMap_eq_zero_iff _).mpr order)).resolve_left nz
  have normal := h.even_normalization inj hg hm (by rw [← half]; exact eq)
  have parity : Even (C.card+1) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k+1,by omega⟩
  unfold EvenException
  rw [size,Nat.add_sub_cancel]
  exact ⟨parity,m,rfl,by omega,normal⟩

end Orbit
end Research.Modulus
end

section -- FormalReduction.Path
namespace Research.Modulus
open Finset

variable {N : ℕ} [NeZero N] {A C : Finset (ZMod N)} {g c : ZMod N}

/-- The two injective basic forms follow from any stable subset
of size at least four. -/
theorem Orbit.Stable.basic (h : Orbit.Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < C.card)
  have closed := h.closure large short inj
  rcases h.shape (by omega) inj closed with equal | ⟨t,out,nz,order,eq,odd⟩
  · subst C
    exact Or.inl (h.binary inj hx short)
  · exact Or.inr (h.even (by omega) inj hx short out nz order eq odd)

/-- Four distinct successive labels at the zero center. -/
theorem four_path_basic_zero (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨C,sub,large,cycle⟩ := four_path_cycle short hv inj path nd
  exact Orbit.Stable.basic ⟨hv,sub,cycle⟩ large short inj

/-- Four distinct successive labels at any affine doubling center.
The board size follows only from the displayed labels. -/
theorem four_path_classification (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x+c ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  let B := A.image (fun x => 1*x+(-c))
  have aff : AffineEquivalent A B := ⟨1,-c,isUnit_one,rfl⟩
  have inside (x) (hx : x ∈ [g,2*g,4*g,8*g]) : x ∈ B :=
    mem_image.mpr ⟨x+c,path x hx,by simp⟩
  have small : N < 2^B.card := by rwa [← aff.card_eq]
  have result := four_path_basic_zero small (aff.valid hv) (aff.doubleInj inj) inside nd
  unfold EvenException at result ⊢
  rw [← aff.card_eq] at result
  rcases result with ⟨mod,pow⟩ | ⟨even,h,eq,mersenne,cyc⟩
  · exact Or.inl ⟨mod,aff.trans pow⟩
  · exact Or.inr ⟨even,h,eq,mersenne,aff.trans cyc⟩

end Research.Modulus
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

theorem no_four_of_nonbasic (board : Board A) (short : M < 2^A.card) (miss : ¬ BasicForms A) :
    NoFour A := by
  intro c b hb ha hd nd
  let g := b-c
  have e : [g,2*g,4*g,8*g].map (·+c) =
      [b,step c b,step c (step c b),step c (step c (step c b))] := by
    simp only [g,List.map_cons,List.map_nil,List.cons.injEq,step]
    exact ⟨by ring,by ring,by ring,by ring,trivial⟩
  have inside (x : ZMod M) (hx : x ∈ [g,2*g,4*g,8*g]) : x+c ∈ A := by
    have mem := List.mem_map_of_mem (f:=fun a => a+c) hx
    rw [e] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    exact mem.elim (fun h => h.symm ▸ (mem_domain.mp hb).1) (fun h =>
      h.elim (fun k => k.symm ▸ (mem_domain.mp hb).2) (fun k =>
        k.elim (fun t => t.symm ▸ (mem_domain.mp ha).2) (fun t => t.symm ▸ (mem_domain.mp hd).2)))
  have nodup : [g,2*g,4*g,8*g].Nodup := List.Nodup.of_map (fun a => a+c) (by rwa [e])
  exact miss (four_path_classification short board.valid
    (fun _ hx _ hy s => board.double _ hx _ hy s) inside nodup)

end
end FormalCenters
end

end Renneson

theorem solution : type_of% @Renneson.FormalCenters.no_four_of_nonbasic := @Renneson.FormalCenters.no_four_of_nonbasic
