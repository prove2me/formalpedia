-- Prove2me | solution 1 for Renneson.Fonollosa.classification
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T19:31:28.978496+00:00
-- url     : https://prove2.me/submissions/fde7831c-b400-47ca-85a5-c5ea95a63dba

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
import Mathlib.Data.Nat.Choose.Central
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
import Definitions.hex_4b.hex_79.Def_RennesonMinModulusDefs03
import Theorems.hex_2f.hex_00.Thm_Renneson_Fonollosa_injective_classification
import Theorems.hex_92.hex_92.Thm_Renneson_Research_Modulus_classified_lift
import Theorems.hex_16.hex_d3.Thm_Renneson_Research_Modulus_smallReduction_proved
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

section -- ExchangePacking
namespace Research.Modulus
open Finset

/-- A word of the right size and sum is the original squarefree multiset. -/
theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]

end Research.Modulus
end

section -- FormalReduction.Projection
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

/-- If a two-element fiber is contained in the board, deleting either
member leaves at most one label in every fiber. -/
theorem antipodal_erase_injective (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Set.InjOn π ↑(A.erase b) := by
  intro x hx y hy he
  obtain ⟨hxb, hxA⟩ := mem_erase.mp hx
  obtain ⟨hyb, hyA⟩ := mem_erase.mp hy
  rcases kernel (x-y) (by rw [map_sub, he, sub_self]) with e | e
  · exact sub_eq_zero.mp e
  exfalso
  let v : Multiset (ZMod N) := {y,a}
  let w : Multiset (ZMod N) := {x,b}
  have nd : w.Nodup := by simp [w,hxb]
  have sub : w ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have within : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl <;> assumption
  have eq : y+a = x+b := by rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  have same := subword_eq_of_valid hv sub within (by simp [w,v])
    (by simpa [w,v] using eq)
  have impossible : b ∈ v := by rw [same]; simp [w]
  simp [v, Ne.symm hyb, Ne.symm hab] at impossible

/-- A projected inventory on representatives can be completed upstairs
by adding one copy of either member of the full fiber. Its multiplicity
at the deleted member then forces the right choice. -/
theorem antipodal_projected_counts (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b)
    (f : ZMod N → ℕ)
    (length : ∑ x ∈ A.erase b, f x = (A.erase b).card)
    (weight : ∑ x ∈ A.erase b, f x • π x = ∑ x ∈ A.erase b, π x) :
    ∀ x ∈ A.erase b, f x = 1 := by
  let base : ZMod N → ℕ := fun x => if x = b then 0 else f x
  have length' : (∑ x ∈ A, base x) = (A.erase b).card := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], add_zero, ← length]
    exact sum_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
  have weight' : π (∑ x ∈ A, base x • x) = π (∑ x ∈ A.erase b, x) := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], zero_smul, add_zero,
      map_sum, map_sum, ← weight]
    apply sum_congr rfl
    intro x hx
    simp only [map_nsmul,base, if_neg (mem_erase.mp hx).1]
  let d := (∑ x ∈ A.erase b, x) - ∑ x ∈ A, base x • x
  have hd : π d = 0 := by simp only [d, map_sub, weight', sub_self]
  obtain ⟨c,hc,hval⟩ : ∃ c ∈ A, (∑ x ∈ A, base x • x) + c = ∑ x ∈ A, x := by
    rw [← sum_erase_add _ (fun x => x) hb]
    rcases kernel d hd with e | e
    · exact ⟨b,hb,congrArg (· + b) (sub_eq_zero.mp e).symm⟩
    · refine ⟨a,ha,?_⟩
      change (∑ x ∈ A.erase b, x) - (∑ x ∈ A, base x • x) = a - b at e
      rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  let g : ZMod N → ℕ := fun x => base x + if x = c then 1 else 0
  have gl : (∑ x ∈ A, g x) = A.card := by
    simp only [g, sum_add_distrib, length']
    simp [hc, card_erase_add_one hb]
  have gw : (∑ x ∈ A, g x • x) = ∑ x ∈ A, x := by
    simp only [g, add_smul, sum_add_distrib]
    simpa [ite_smul, hc] using hval
  have ones := hv g gl gw
  have cb : b = c := by
    by_contra h
    simpa [g,base,h] using ones b hb
  intro x hx
  simpa [g, base, ← cb, (mem_erase.mp hx).1] using ones x (mem_of_mem_erase hx)

/-- Projection with kernel of order two and a full fiber preserves
validity and decreases the cardinality by exactly one. -/
theorem antipodal_projection (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (same : π a = π b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Valid (A.image π) ∧ (A.image π).card + 1 = A.card := by
  have inj := antipodal_erase_injective π hv ha hb hab kernel
  have eq : A.image π = (A.erase b).image π := by
    apply Subset.antisymm _ (image_mono π (erase_subset _ _))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x = b
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab,ha⟩, h.symm ▸ same⟩
    · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h,hx⟩, rfl⟩
  rw [eq]
  constructor
  · intro f length weight z hz
    rw [sum_image inj, card_image_of_injOn inj] at length
    rw [sum_image inj, sum_image inj] at weight
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact antipodal_projected_counts π hv ha hb kernel (f ∘ π) length weight x hx
  · rw [card_image_of_injOn inj, card_erase_add_one hb]

end FullFiber

section Cyclic

variable {N m : ℕ}

/-- The only possible obstruction to injective doubling in a cyclic
group is its unique nonzero involution, including for odd moduli. -/
theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)

/-- A board carrying a collision has even modulus. -/
theorem even_of_not_doubleInj {A : Finset (ZMod N)} (h : ¬ DoubleInj A) :
    ∃ m, N = 2*m := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, _, y, _, he, hn⟩ := h
  exact ⟨(x-y).val, (double_collision he hn).symm⟩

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

theorem foldMap_full_fiber [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) :
    ∃ a ∈ A, a + (m : ZMod (2*m)) ∈ A := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hn⟩ := h
  have e : x-y = (m : ZMod (2*m)) :=
    (foldMap_kernel _ (by rw [map_sub, (foldMap_eq_iff x y).mpr he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)
  exact ⟨y,hy, by rwa [add_comm, ← sub_eq_iff_eq_add.mp e]⟩

theorem half_ne_zero [NeZero m] : (m : ZMod (2*m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by have := NeZero.pos m; omega)

theorem half_add_half (m : ℕ) : (m : ZMod (2*m)) + m = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- Every board containing an antipodal pair projects to a valid
board with precisely one fewer label. -/
theorem fold_preserves [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) :
    Valid (A.image (foldMap m)) ∧ (A.image (foldMap m)).card + 1 = A.card := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  have ne : a + (m : ZMod (2*m)) ≠ a := by
    simpa using (half_ne_zero (m := m))
  apply antipodal_projection (foldMap m).toAddMonoidHom hv hb ha ne
  · change foldMap m (a+m) = foldMap m a
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro t ht
    simpa using foldMap_kernel t ht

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

end Research.Modulus
end

section -- FormalReduction.BinaryLift
namespace Research.Modulus
open Finset

variable {N m r j : ℕ}

theorem mem_binaryCoins {x : ZMod N} :
    x ∈ binaryCoins r N ↔ ∃ i < r, (2 : ZMod N)^i = x := by
  simp [binaryCoins,mem_image]

theorem binary_wrap (eq : m + 2^j = 2^r) :
    (2 : ZMod m)^r = 2^j := by
  have he := congrArg (fun k : ℕ => (k : ZMod m)) eq
  simpa using he.symm

theorem binary_closed (eq : m + 2^j = 2^r) (hj : j < r) :
    ∀ x ∈ binaryCoins r m, x+x-0 ∈ binaryCoins r m := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [sub_zero, ← two_mul, ← pow_succ']
  apply mem_binaryCoins.mpr
  by_cases h : i+1 = r
  · exact ⟨j,hj,by rw [h,binary_wrap eq]⟩
  · exact ⟨i+1,by omega,rfl⟩

end Research.Modulus
end

section -- FormalReduction.Deficit
namespace Research.Modulus
open Finset

variable {N m n r j : ℕ}

theorem powers_sum_add_one (R : Type*) [CommSemiring R] (k : ℕ) :
    (∑ i ∈ range k, (2 : R)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ,mul_two]

theorem large_binary_modulus (eq : N + 2^j = 2^n) (hj : j < n) :
    2^(n-1) ≤ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  rw [pow_succ] at eq
  have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ r by omega)
  omega

end Research.Modulus
end

section -- FormalReduction.EvenCycle
namespace Research.Modulus
open Finset

variable {N h r : ℕ}

theorem mem_evenCycle {x : ZMod N} :
    x ∈ evenCycle r N ↔ ∃ i < r, (2 : ZMod N)^(i+1) = x := by
  simp [evenCycle,binaryCoins,mem_image,pow_succ']

theorem evenCycle_card (large : 2^r ≤ N) : (evenCycle r N).card = r := by
  have large' : 2^((r+1)-1) ≤ N := by simpa
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range (r+1)) :=
    card_image_iff.mp ((binaryCoins_card_of_large large').trans (card_range _).symm)
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  rw [e, card_image_of_injOn,card_range]
  intro i hi j hj he
  exact Nat.succ.inj (inj (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))
                            (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj))) he)

theorem evenCycle_stable (eq : N + 2 = 2^(r+1)) (hr : 0 < r) :
    (evenCycle r N).image (fun x => x+x) = evenCycle r N := by
  have wrap : (2 : ZMod N)^(r+1) = 2 := by
    simpa using binary_wrap (m := N) (j := 1) (r := r+1) (by simpa)
  symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
  cases i with
  | zero =>
    have last : (2 : ZMod N)^r ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨r-1,by omega,by rw [Nat.sub_add_cancel hr]⟩
    exact mem_image.mpr ⟨_,last,by rw [← two_mul, ← pow_succ',wrap,pow_one]⟩
  | succ i =>
    have prev : (2 : ZMod N)^(i+1) ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨i,by omega,rfl⟩
    exact mem_image.mpr ⟨_,prev,by rw [← two_mul, ← pow_succ']⟩

theorem involution_outside_stable {C : Finset (ZMod N)}
    (cycle : C.image (fun x => x+x) = C)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0) : t ∉ C := by
  intro ht
  have z : (0 : ZMod N) ∈ C := by
    rw [← cycle]
    exact mem_image.mpr ⟨t,ht,order⟩
  have inj : Set.InjOn (fun x : ZMod N => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  exact hn (inj ht z (by simpa))

end Research.Modulus
end

section -- FormalReduction.Reduction
namespace Research.Modulus
open Finset

/-- Descent from any size at least six to the injective cases
and the small boundary. The last lift cannot pass through an
exceptional cycle. -/
theorem classification_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) {N : ℕ} {A : Finset (ZMod N)}
    (hN : 0 < N) (size : 6 ≤ A.card) (short : N < 2^A.card)
    (hv : Valid A) : BinaryForm A ∨ EvenException A := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases inj : DoubleInj A
    · rcases base N A hN size short hv inj with ⟨mod,aff⟩ | exc
      · exact Or.inl ⟨0,by omega,by simpa,by rw [pow_zero]; omega,aff⟩
      · exact Or.inr exc
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj inj
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    obtain ⟨vb,card⟩ := fold_preserves hv inj
    have smallM : m < 2^(A.image (foldMap m)).card := by
      rw [← card,pow_succ] at short
      omega
    apply Or.inl
    apply classified_lift hv inj size
    by_cases six : A.card = 6
    · have eq : (A.image (foldMap m)).card = 5 := by omega
      rw [eq] at smallM
      exact Or.inl (small.2 m A hm smallM six hv inj)
    · exact ih m (by omega) hm (by omega) smallM vb

end Research.Modulus
end

section -- FormalReduction.Carrying
namespace Research.Modulus
open Finset

variable {N n j : ℕ}

/-- Converse to word_eq_of_valid. -/
theorem valid_of_words {A : Finset (ZMod N)}
    (unique : ∀ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ A) →
      w.card = A.card → w.sum = A.val.sum → w = A.val) : Valid A := by
  intro f len total x hx
  let w := A.val.bind (fun y => Multiset.replicate (f y) y)
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    obtain ⟨z,hz,he⟩ := Multiset.mem_bind.mp hy
    exact (Multiset.eq_of_mem_replicate he).symm ▸ hz
  have length : w.card = A.card := by
    simp only [w,Multiset.card_bind,Function.comp_def,Multiset.card_replicate]
    exact len
  have sum : w.sum = A.val.sum := by
    have target : A.val.sum = ∑ y ∈ A, y := by
      change _ = (A.val.map id).sum
      rw [Multiset.map_id]
    rw [target]
    simp only [w,Multiset.sum_bind,Multiset.sum_replicate]
    exact total
  have eq := unique _ inside length sum
  have pos (y) (hy : y ∈ A) : 1 ≤ f y := by
    have yw : y ∈ w := eq.symm ▸ (show y ∈ A.val from hy)
    obtain ⟨z,_,he⟩ := Multiset.mem_bind.mp yw
    obtain ⟨nz,rfl⟩ := Multiset.mem_replicate.mp he
    omega
  have ones : (∑ _y ∈ A, (1:ℕ)) = ∑ y ∈ A, f y := by simpa using len.symm
  exact ((Finset.sum_eq_sum_iff_of_le pos).mp ones x hx).symm

/-- A word that is not squarefree has a pair that can be carried. -/
theorem repeated_word {α : Type*} {w : Multiset α} (h : ¬ w.Nodup) :
    ∃ (x : α) (v : Multiset α), w = x ::ₘ x ::ₘ v := by
  classical
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < w.count x by omega))
  rw [Multiset.count_cons_self] at hx
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < v.count x by omega))
  exact ⟨x,u,rfl⟩

/-- Sum of least nonnegative representatives, with multiplicity. -/
def wordHeight {N : ℕ} (w : Multiset (ZMod N)) : ℕ := (w.map ZMod.val).sum

theorem wordHeight_cast [NeZero N] (w : Multiset (ZMod N)) :
    (wordHeight w : ZMod N) = w.sum := by
  rw [wordHeight, Nat.cast_multiset_sum, Multiset.map_map]
  have e : (fun k : ℕ => (k : ZMod N)) ∘ ZMod.val = id := by
    funext x
    exact ZMod.natCast_zmod_val x
  rw [e,Multiset.map_id]

theorem card_le_wordHeight {A : Finset (ZMod N)} (positive : ∀ x ∈ A, 0 < x.val)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A) : w.card ≤ wordHeight w := by
  induction w using Multiset.induction_on with
  | empty => simp [wordHeight]
  | @cons x w ih =>
    have pos := positive _ (support x (Multiset.mem_cons_self _ _))
    have less := ih (fun y hy => support y (Multiset.mem_cons_of_mem hy))
    simp only [wordHeight, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at less ⊢
    omega

/-- The height floor survives a carry if every wrap produces a
label at least as large as the floor. A squarefree remainder with
the same residue must include the whole board. -/
theorem carry_unique [NeZero N] {A : Finset (ZMod N)} {b : ℕ}
    (positive : ∀ x ∈ A, 0 < x.val)
    (stable : ∀ x ∈ A, x+x ∈ A)
    (wrap : ∀ x ∈ A, (x+x).val = x.val+x.val ∨ b ≤ (x+x).val)
    (small : wordHeight A.val < N + b)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ A.card) (height : b ≤ wordHeight w)
    (sum : w.sum = A.val.sum) : w = A.val := by
  by_cases nd : w.Nodup
  · have sub : w ≤ A.val := (Multiset.le_iff_subset nd).mpr (fun {_} hx => support _ hx)
    let rest := A.val - w
    have e : w+rest = A.val := add_tsub_cancel_of_le sub
    have hs : rest.sum = 0 := by
      have hh := congrArg Multiset.sum e
      rw [Multiset.sum_add,sum] at hh
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have ht : wordHeight w + wordHeight rest = wordHeight A.val := by
      rw [← e]
      simp [wordHeight]
    have lt : wordHeight rest < N := by omega
    have dv : N ∣ wordHeight rest :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((wordHeight_cast rest).trans hs)
    have hz : wordHeight rest = 0 :=
      Nat.eq_zero_of_dvd_of_lt dv lt
    have cs := card_le_wordHeight positive (w := rest)
      (fun x hx => Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
    have zr : rest = 0 := Multiset.card_eq_zero.mp (by omega)
    rwa [zr,add_zero] at e
  · obtain ⟨x,v,rfl⟩ := repeated_word nd
    have hx : x ∈ A := support _ (Multiset.mem_cons_self _ _)
    let W := (x+x) ::ₘ v
    have within : ∀ y ∈ W, y ∈ A := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact stable _ hx
      · exact support _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
    have shorter : W.card < (x ::ₘ x ::ₘ v).card := by simp [W]
    have bound : b ≤ wordHeight W := by
      simp only [W, wordHeight, Multiset.map_cons, Multiset.sum_cons] at height ⊢
      rcases wrap x hx with e | e <;> omega
    have sums : W.sum = A.val.sum := by simpa [W,add_assoc] using sum
    have eq := carry_unique positive stable wrap small within (shorter.le.trans len) bound sums
    rw [eq] at shorter
    exact (not_lt_of_ge len shorter).elim
termination_by w.card

theorem power_label_val (large : 2^(n-1) < N) {i : ℕ} (hi : i < n) :
    ((2 : ZMod N)^i).val = 2^i := by
  have cmp : 2^i < N :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ n-1)) large
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.val_natCast_of_lt cmp

theorem binary_positive (large : 2^(n-1) < N) :
    ∀ x ∈ binaryCoins n N, 0 < x.val := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [power_label_val large hi]
  positivity

theorem binary_height (large : 2^(n-1) < N) :
    wordHeight (binaryCoins n N).val + 1 = 2^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) :=
    card_image_iff.mp ((binaryCoins_card_of_large large.le).trans (card_range _).symm)
  change (∑ x ∈ binaryCoins n N, x.val) + 1 = 2^n
  rw [binaryCoins, sum_image inj, ← powers_sum_add_one ℕ n]
  exact congrArg (· + 1) (sum_congr rfl fun _ hi => power_label_val large (mem_range.mp hi))

/-- The height condition in this lemma is 2^j. For the Mersenne
cycle it is one, so even a short nonempty word is impossible. -/
theorem binary_word_unique (large : 2^(n-1) < N)
    (eq : N + 2^j = 2^n) (hj : j < n)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ binaryCoins n N)
    (len : w.card ≤ n) (coins : 2^j ≤ w.card)
    (sum : w.sum = (binaryCoins n N).val.sum) : w = (binaryCoins n N).val := by
  have : NeZero N := ⟨(Nat.zero_le _ |>.trans_lt large).ne'⟩
  have pos := binary_positive large
  apply carry_unique (b := 2^j) pos _ _ _ support _ (coins.trans (card_le_wordHeight pos support)) sum
  · intro x hx
    simpa using binary_closed eq hj x hx
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
    rw [← two_mul, ← pow_succ']
    by_cases h : i+1 = n
    · exact Or.inr (by rw [h,binary_wrap eq,power_label_val large hj])
    · exact Or.inl (by rw [power_label_val large (by omega : i+1 < n),
        power_label_val large hi, pow_succ, mul_two])
  · have := binary_height large
    omega
  · rwa [binaryCoins_card_of_large large.le]

theorem two_pow_strict_above (hn : 3 ≤ n) : n < 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [Nat.succ_sub_one]
    rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    omega

theorem binary_strict_large (hn : 3 ≤ n) (eq : N + 2^j = 2^n) (small : 2^j ≤ n) :
    2^(n-1) < N := by
  have := two_pow_strict_above hn
  rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]] at eq
  omega

theorem valid_pair {x y : ZMod N} (h : x ≠ y) : Valid ({x,y} : Finset (ZMod N)) := by
  intro f len total z hz
  simp [h] at len total
  have fx : f x = 1 := by
    by_contra hn
    have d : (f x = 0 ∧ f y = 2) ∨ (f x = 2 ∧ f y = 0) := by omega
    rcases d with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [hx,hy] at total <;> grind
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> omega

/-- Attainment throughout the entire claimed spectrum. -/
theorem valid_binary_of_deficit (hn : 2 ≤ n) (eq : N + 2^j = 2^n)
    (small : 2^j ≤ n) : Valid (binaryCoins n N) := by
  have hj : j < n := by
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  by_cases two : n = 2
  · subst n
    have large := large_binary_modulus eq hj
    have two := binaryCoins_card_of_large large
    obtain ⟨x,y,hxy,e⟩ := Finset.card_eq_two.mp two
    rw [e]
    exact valid_pair hxy
  have large := binary_strict_large (by omega) eq small
  apply valid_of_words
  intro w support len sum
  rw [binaryCoins_card_of_large large.le] at len
  exact binary_word_unique large eq hj support len.le (by omega) sum

end Research.Modulus
end

section -- FormalReduction.Exception
namespace Research.Modulus
open Finset

variable {N r h : ℕ}

theorem split_insert_word {A : Finset (ZMod N)} {t : ZMod N}
    (w : Multiset (ZMod N)) (support : ∀ x ∈ w, x ∈ insert t A) :
    ∃ (k : ℕ) (v : Multiset (ZMod N)), (∀ x ∈ v, x ∈ A) ∧
        w = Multiset.replicate k t + v := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @cons x w ih =>
    obtain ⟨k,v,inside,rfl⟩ := ih (fun y hy => support y (Multiset.mem_cons_of_mem hy))
    have hx := support x (Multiset.mem_cons_self _ _)
    rcases mem_insert.mp hx with e | e
    · subst x
      exact ⟨k+1,v,inside,by rw [Multiset.replicate_succ,Multiset.cons_add]⟩
    · refine ⟨k,x ::ₘ v,?_,by rw [Multiset.add_cons]⟩
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact e
      · exact inside y hy

theorem odd_smul_involution {t : ZMod N} (order : t+t = 0)
    {k : ℕ} (odd : Odd k) : k • t = t := by
  obtain ⟨i,rfl⟩ := odd
  rw [add_nsmul,one_nsmul,mul_nsmul,two_nsmul,order,smul_zero,zero_add]

theorem evenCycle_height (large : 2^r < N) :
    wordHeight (evenCycle r N).val + 2 = 2^(r+1) := by
  have large' : 2^((r+1)-1) < N := by simpa
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  have inj : Set.InjOn (fun i => (2 : ZMod N)^(i+1)) ↑(range r) := by
    apply card_image_iff.mp
    rw [← e,evenCycle_card large.le,card_range]
  change (∑ x ∈ evenCycle r N, x.val) + 2 = 2^(r+1)
  rw [e, sum_image inj]
  have same : (∑ i ∈ range r, ((2 : ZMod N)^(i+1)).val) = (∑ i ∈ range r, 2^i) * 2 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [power_label_val large' (Nat.succ_lt_succ (mem_range.mp hi)),pow_succ]
  rw [same,pow_succ,← powers_sum_add_one ℕ r,add_mul,one_mul]

/-- A stable set whose natural representatives sum to the modulus
admits no shorter nonempty zero-sum word. -/
theorem stable_cycle_shortest [NeZero N] {C : Finset (ZMod N)}
    (positive : ∀ x ∈ C, 0 < x.val)
    (cycle : C.image (fun x => x+x) = C)
    (height : wordHeight C.val = N)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ C)
    (nonempty : 1 ≤ w.card) (short : w.card ≤ C.card)
    (sum : w.sum = 0) : w = C.val := by
  have closed (x) (hx : x ∈ C) : x+x ∈ C := cycle ▸ mem_image_of_mem (fun z => z+z) hx
  have zero : C.val.sum = 0 := by rw [← wordHeight_cast,height,ZMod.natCast_self]
  exact carry_unique positive closed (fun x hx => Or.inr (positive _ (closed x hx)))
    (by omega : wordHeight C.val < N+1) support short
    (nonempty.trans (card_le_wordHeight positive support)) (sum.trans zero.symm)

/-- Generic parity criterion. A map to Z/2 separates the cycle from
the involution. -/
theorem valid_insert_involution_iff [NeZero N] {C : Finset (ZMod N)}
    (size : 1 ≤ C.card)
    (positive : ∀ x ∈ C, 0 < x.val)
    (cycle : C.image (fun x => x+x) = C)
    (height : wordHeight C.val = N)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0)
    (π : ZMod N →+ ZMod 2) (parity : π t = 1)
    (even : ∀ x ∈ C, π x = 0) :
    Valid (insert t C) ↔ Even (C.card+1) := by
  have out := involution_outside_stable cycle order hn
  have zero : C.val.sum = 0 := by rw [← wordHeight_cast,height,ZMod.natCast_self]
  have one : (insert t C).val.sum = t := by rw [Finset.insert_val_of_notMem out,Multiset.sum_cons,zero,add_zero]
  have size' : (insert t C).card = C.card+1 := card_insert_of_notMem out
  constructor
  · intro hv
    by_contra he
    have odd : Odd (C.card+1) := Nat.not_even_iff_odd.mp he
    let w := Multiset.replicate (C.card+1) t
    have support : ∀ x ∈ w, x ∈ insert t C := by
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact mem_insert_self _ _
    have same := word_eq_of_valid hv support (by simp [w,size']) (by
      rw [one,Multiset.sum_replicate,odd_smul_involution order odd])
    have nd : w.Nodup := same ▸ (insert t C).nodup
    have count := Multiset.nodup_iff_count_le_one.mp nd t
    have cardinal : C.card+1 ≤ 1 := by simpa [w] using count
    omega
  · intro he
    apply valid_of_words
    intro w support len sum
    obtain ⟨k,v,inside,rfl⟩ := split_insert_word w support
    rw [Multiset.card_add,Multiset.card_replicate,size'] at len
    rw [Multiset.sum_add,Multiset.sum_replicate,one] at sum
    have vz : π v.sum = 0 := by
      clear len sum support
      induction v using Multiset.induction_on with
      | empty => simp
      | @cons x v ih =>
        rw [Multiset.sum_cons,map_add,even _ (inside _ (Multiset.mem_cons_self _ _)),
          ih (fun _ hx => inside _ (Multiset.mem_cons_of_mem hx)),zero_add]
    have p := congrArg π sum
    rw [map_add,map_nsmul,vz,parity,add_zero,nsmul_eq_mul,mul_one] at p
    have odd : Odd k := ZMod.natCast_eq_one_iff_odd.mp p
    rw [odd_smul_involution order odd] at sum
    have nz : 1 ≤ v.card := by
      obtain ⟨i,hi⟩ := odd
      obtain ⟨j,hj⟩ := he
      omega
    have bound : v.card ≤ C.card := by
      obtain ⟨i,hi⟩ := odd
      omega
    have total : v.sum = 0 := add_left_cancel (sum.trans (add_zero _).symm)
    have eq := stable_cycle_shortest positive cycle height inside nz bound total
    have card : v.card = C.card := congrArg Multiset.card eq
    rw [show k = 1 by omega,eq,Finset.insert_val_of_notMem out]
    simp

theorem even_exception_valid_iff [NeZero h]
    (eq : h+1 = 2^r) (hr : 3 ≤ r) :
    Valid (insert (h : ZMod (2*h)) (evenCycle r (2*h))) ↔ Even (r+1) := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have large : 2^r < 2*h := by omega
  have mod : 2*h + 2 = 2^(r+1) := by rw [pow_succ]; omega
  have size := evenCycle_card large.le
  have pos : ∀ x ∈ evenCycle r (2*h), 0 < x.val := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
    rw [power_label_val (by simpa : 2^((r+1)-1) < 2*h) (Nat.succ_lt_succ hi)]
    positivity
  have stable := evenCycle_stable mod (by omega)
  have height : wordHeight (evenCycle r (2*h)).val = 2*h := by
    have := evenCycle_height large
    omega
  let π := ZMod.castHom (dvd_mul_right 2 h) (ZMod 2)
  have parity : π (h : ZMod (2*h)) = 1 := by
    rw [map_natCast,ZMod.natCast_eq_one_iff_odd]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [pow_succ] at eq
    exact ⟨2^k-1,by omega⟩
  have even : ∀ x ∈ evenCycle r (2*h), π x = 0 := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rw [map_mul,map_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul]
  have criterion := valid_insert_involution_iff (by omega : 1 ≤ (evenCycle r (2*h)).card)
    pos stable height (half_add_half h) half_ne_zero π.toAddMonoidHom parity even
  rwa [size] at criterion

end Research.Modulus
end

section -- FormalReduction.Result
namespace Research.Modulus
open Finset

variable {N : ℕ} {A : Finset (ZMod N)}

/-- Sufficiency of the binary branch, at every allowed deficit. -/
theorem BinaryForm.valid (form : BinaryForm A) (hn : 2 ≤ A.card) : Valid A := by
  obtain ⟨j,_,eq,bound,aff⟩ := form
  exact aff.symm.valid (valid_binary_of_deficit hn eq bound)

/-- Sufficiency of the even exceptional branch. -/
theorem EvenException.valid (form : EvenException A) (hn : 4 ≤ A.card) : Valid A := by
  obtain ⟨even,h,rfl,eq,aff⟩ := form
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ A.card-1 by omega)
  have : NeZero h := ⟨by omega⟩
  apply aff.symm.valid
  apply (even_exception_valid_iff eq (by omega)).mpr
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ A.card)]

/-- Necessary and sufficient conditions below the cube for all
boards of size at least six, conditional only on the injective base. -/
theorem classification_iff (base : InjectiveBaseTheorem)
    (hN : 0 < N) (hn : 6 ≤ A.card) (short : N < 2^A.card) :
    Valid A ↔ BinaryForm A ∨ EvenException A := by
  refine ⟨classification_of_injective_base base smallReduction_proved hN hn short, ?_⟩
  rintro (binary | exceptional)
  · exact binary.valid (by omega)
  · exact exceptional.valid (by omega)

end Research.Modulus
end

section -- Fonollosa
namespace Fonollosa

open Finset Research.Modulus Research.Modulus.SignedRows
open FormalCenters FormalExchange FormalSteps

/-- Classification up to multiplication by a unit and translation. -/
theorem classification {M : ℕ} {A : Finset (ZMod M)}
    (pos : 0 < M) (hn : 6 ≤ A.card) (short : M < 2^A.card) :
    Valid A ↔ BinaryForm A ∨ EvenException A :=
  classification_iff injective_classification pos hn short

end Fonollosa
end

end Renneson

theorem solution : type_of% @Renneson.Fonollosa.classification := @Renneson.Fonollosa.classification
