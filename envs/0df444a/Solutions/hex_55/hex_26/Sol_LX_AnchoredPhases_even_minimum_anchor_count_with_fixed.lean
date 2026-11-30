-- Prove2me | solution 1 for LX.AnchoredPhases.even_minimum_anchor_count_with_fixed
-- status  : ACCEPTED   (prove)
-- author  : @chaos-ghost
-- created : 2026-11-02T20:41:21.333596+00:00
-- url     : https://prove2.me/submissions/9513a56a-9c2c-4ba5-9096-75ba2a36e798

/-
Adapted from https://github.com/snow-ghost/glushkov-lx-lean at 8cddcd222b591673dc63475d9d45b9ed5c6eb92c.
MIT License

Copyright (c) 2026 S. Uskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib
import Definitions.hex_49.hex_5d.Def_LX_AffineCrossings
import Definitions.hex_13.hex_79.Def_LX_AffineLift
import Definitions.hex_f4.hex_61.Def_LX_AnchoredPhases
import Definitions.hex_27.hex_28.Def_LX_ClockwiseLiftCount
import Definitions.hex_15.hex_d4.Def_LX_FiniteCutLoad
import Definitions.hex_ef.hex_95.Def_LX_FiniteDescentRank
import Definitions.hex_aa.hex_b9.Def_LX_FiniteInversionBalance
import Definitions.hex_7f.hex_1a.Def_LX_FiniteWindow
import Definitions.hex_b6.hex_b9.Def_LX_FixedCountReflection
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_31.hex_13.Def_LX_MinimumHeightRanks
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_ed.hex_38.Def_LX_SymmetricWordMetric
import Definitions.hex_0f.hex_d9.Def_LX_WordMetric
import Theorems.hex_ea.hex_ea.Thm_LX_AnchoredPhases_minimum_height_ranks

namespace Int
end Int
namespace LX
end LX
namespace LX.AffineScan
end LX.AffineScan
namespace LX.AnchoredPhases
end LX.AnchoredPhases
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCoordinates
end LX.Core.FiniteCoordinates
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
namespace LX.Core.FiniteGaps
end LX.Core.FiniteGaps
namespace LX.Core.FiniteWindow
end LX.Core.FiniteWindow
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PeriodicBuffer
end LX.Core.PeriodicBuffer
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.PrunedLift
end LX.Core.PrunedLift
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace LX.PairCore
end LX.PairCore
namespace List
end List

section
/-! Compatibility aliases for core if-then-else lemmas renamed after Lean 4.33.1.
The source proof bodies use the newer names; these aliases preserve their types.
-/
namespace LX
universe u

theorem ite_eq_left {α : Sort u} {p : Prop} {inst : Decidable p} {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort u} {p : Prop} {inst : Decidable p} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := if_neg h

end LX

namespace List
universe u

end List

/-
The following proof is adapted from Mathlib, copyright (c) 2026 Seewoo Lee,
licensed under Apache 2.0. Source revision 56a005855ea17e0b0958f73ec801ae140b0a1679,
Mathlib/Algebra/Order/Floor/BigOperators.lean, lines 28-45.
-/
namespace Int
open scoped BigOperators


end Int

end

section
/-!
The L/R/X Cayley graph on `Equiv.Perm (Fin n)`. Right multiplication acts
on positions: `L` rotates the list to the left, `R` to the right, and `X`
exchanges its first two entries. The extended diameter avoids the convention
that a disconnected graph has natural-valued diameter zero.
-/
namespace LX.Core



















@[simp] theorem eval_nil {n : ℕ} [NeZero n] : eval (n := n) [] = 1 := rfl

@[simp] theorem eval_cons {n : ℕ} [NeZero n] (a : Letter) (w : List Letter) :
    eval (n := n) (a :: w) = a.eval * eval w := by simp [eval]

@[simp] theorem eval_append {n : ℕ} [NeZero n] (u v : List Letter) :
    eval (n := n) (u ++ v) = eval u * eval v := by simp [eval]






end LX.Core

end

section
/-!
A balanced phase lift of an actual permutation, with subset majorization.
We minimize the nonnegative integer sum of squared displacements over all
balanced lifts and phases. Phase shifts yield majorization directly, without
assuming an affine inversion formula or a pre-existing bounded lift.
-/
namespace LX.Core.AffineLift
open scoped BigOperators







theorem canonical_lift {n : ℕ} (p : State n) :
    IsLift p 0 (fun i => (p.symm i : ℤ) - (i : ℤ)) := by
  constructor
  · rw [Finset.sum_sub_distrib]
    have h := Equiv.sum_comp p.symm (fun i : Fin n => (i : ℤ))
    rw [h]
    simp
  · intro i
    simp [Int.ModEq]




















end LX.Core.AffineLift

end

section
/-! Signed affine crossing data obtained from an actual balanced phase lift.
The row-sum identity is proved from bijectivity of endpoint residues. -/
namespace LX.Core.AffineLift
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem cast_eq_of_modEq {a b : ℤ} (h : Int.ModEq (n : ℤ) a b) :
    (a : Fin n) = (b : Fin n) := by
  apply Fin.ext
  rw [Fin.val_intCast, Fin.val_intCast]
  exact congrArg Int.toNat h




















@[simp] theorem crossing_self (d : Fin n → ℤ) (i : Fin n) : crossing d i i = 0 := by
  simp [crossing, crossingNumerator]









end LX.Core.AffineLift

end

section
/-! Physical positions, a paid cursor, and literal L/R/X words.
Every physical operation is proved to induce the same visible generator.
A realized balanced lift ends at the original target in its exact orientation. -/
namespace LX.Core.PhysicalModel
open scoped Fin.IntCast Fin.NatCast Fin.CommRing
open AffineLift



variable {n : ℕ} [NeZero n]















@[simp] theorem visible_initial : visible (initial (n := n)) = 1 := by
  simp [visible, initial]


end LX.Core.PhysicalModel

end

section
/-! Displacements of finite permutations define balanced affine lifts.
The canonical finite lift has phase zero. -/
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {b : ℕ}



theorem canonical_lift (p : State b) : AffineLift.IsLift p.symm 0 (_root_.LX.Core.FiniteCuts.displacement p) := by
  unfold _root_.LX.Core.FiniteCuts.displacement
  simpa only [Equiv.symm_symm] using AffineLift.canonical_lift p.symm


end LX.Core.FiniteCuts

end

section
/-! Extend a finite permutation to a contiguous window of a larger ambient
permutation, fixing every external label. No ambient size is changed. -/
namespace LX.Core.FiniteWindow
variable {n b : ℕ}



















@[simp] theorem permutation_embed (W : Window n b) (p : State b) (i : Fin b) :
    permutation W p (embed W i)=embed W (p i) := p.extendDomain_apply_image (windowEquiv W) i



@[simp] theorem permutation_symm (W : Window n b) (p : State b) :
    (permutation W p).symm=permutation W p.symm := rfl







end LX.Core.FiniteWindow

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}



@[simp] theorem mem_descendingPositions (p : State n) (i : Fin n) :
    i ∈ descendingPositions p ↔ (p i).val < i.val := by
  simp [descendingPositions]









@[simp] theorem descending_positions_one : descendingPositions (1 : State n) = ∅ := by
  ext i
  simp




















end LX.Core.FiniteCuts

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}



theorem clockwise_representative_bounds (p : State n) (i : Fin n) :
    (i : ℤ) ≤ clockwiseRepresentative p i ∧ clockwiseRepresentative p i < (i : ℤ)+n := by
  have hi := i.isLt
  have hp := (p i).isLt
  unfold clockwiseRepresentative
  split_ifs <;> omega

theorem clockwise_representative_modEq (p : State n) (i : Fin n) :
    Int.ModEq (n : ℤ) (clockwiseRepresentative p i) (p i : ℤ) := by
  unfold clockwiseRepresentative
  split_ifs <;> simp [Int.ModEq]



theorem clockwise_representative_mass (p : State n) :
    (∑ i : Fin n, (clockwiseRepresentative p i-(i : ℤ))) =
      (n : ℤ)*((descendingPositions p).card : ℤ) := by
  have hp : (∑ i : Fin n, _root_.LX.Core.FiniteCuts.displacement p i)=0 := (canonical_lift p).1
  have hpoint (i : Fin n) : clockwiseRepresentative p i-(i : ℤ) =
      _root_.LX.Core.FiniteCuts.displacement p i+(if (p i).val < i.val then (n : ℤ) else 0) := by
    unfold clockwiseRepresentative _root_.LX.Core.FiniteCuts.displacement
    ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, hp, zero_add]
  rw [← Finset.sum_filter]
  simp [descendingPositions, mul_comm]




end LX.Core.FiniteCuts

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}



@[simp] theorem inversion_indicator_self (p : State n) (i : Fin n) :
    inversionIndicator p i i=0 := by simp [inversionIndicator]















end LX.Core.FiniteCuts

end

section
namespace LX.Core



@[simp] theorem Letter.eval_inverse {n : ℕ} [NeZero n] (c : Letter) :
    c.inverse.eval (n := n) = (c.eval)⁻¹ := by
  cases c <;> simp [inverse, Letter.eval, L, R, X]








end LX.Core

end

section
/-! Directed LX words. No inverse generator is included in the alphabet.
The target bound is a proposition, not an axiom or an assumed estimate. -/
namespace LX









@[simp] theorem eval_nil {n : ℕ} [NeZero n] : eval (n := n) [] = 1 := rfl

@[simp] theorem eval_append {n : ℕ} [NeZero n] (u v : List Letter) :
    eval (n := n) (u ++ v) = eval u * eval v := by
  simp [eval]





























end LX

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.Core.FiniteCuts LX.AffineScan
variable {n : ℕ} [NeZero n]









theorem permutation_anchor (p : State n) (a : Fin n) : permutation p a a = a := by
  simp [permutation]






















end LX.AnchoredPhases

end

section
/-! Exact subset capacity for injective integer coordinates in a finite
interval. The endpoints need not be consecutive. -/
namespace LX.Core.FiniteCoordinates
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem range_sum_twice (k : ℕ) : 2*(∑ i ∈ Finset.range k, (i : ℤ))=(k : ℤ)*(k-1) := by
  by_cases hk : k=0
  · simp [hk]
  · have h := Finset.sum_range_id_mul_two k
    have hz := congrArg (fun a : ℕ => (a : ℤ)) h
    push_cast at hz
    rw [Nat.cast_sub (by omega : 1 ≤ k)] at hz
    norm_num at hz
    nlinarith


end LX.Core.FiniteCoordinates

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.Core.FiniteCuts LX.AffineScan
variable {n : ℕ} [NeZero n]



theorem clockwise_difference_value (q : State n) (i : Fin n) :
    clockwiseRepresentative q i-(i : ℤ)=((q i-i : Fin n) : ℤ) := by
  have hb := clockwise_representative_bounds q i
  have hc := LX.Core.AffineLift.cast_eq_of_modEq (clockwise_representative_modEq q i)
  have hm : ((clockwiseRepresentative q i-(i : ℤ) : ℤ) : Fin n)=q i-i := by
    simp only [Int.cast_sub,Int.cast_natCast,Fin.cast_val_eq_self,hc]
  have hh := congrArg (fun x : Fin n => (x : ℤ)) hm
  simp only [Fin.val_intCast] at hh
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_of_nonneg (by omega)] at hh
  exact hh














end LX.AnchoredPhases

end

section
namespace LX.Core.FiniteCuts
open scoped Fin.NatCast Fin.CommRing
variable {n : ℕ}



@[simp] theorem mem_fixedPositions (p : State n) (i : Fin n) :
    i ∈ fixedPositions p ↔ p i=i := by simp [fixedPositions]









end LX.Core.FiniteCuts

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.Core.FiniteCuts LX.AffineScan
variable {n : ℕ} [NeZero n]

theorem offset_difference_mass (p : State n) (a : Fin n) :
    (∑ i : Fin n, ((p i-i-(p a-a) : Fin n) : ℤ))=(n : ℤ)*height p a := by
  have hm := clockwise_representative_mass (permutation p a)
  simp_rw [clockwise_difference_value] at hm
  have he (i : Fin n) : permutation p a i-i=p i-i-(p a-a) := by
    change p i+(a-p a)-i=p i-i-(p a-a)
    abel
  simpa only [he,height] using hm


end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]









theorem cyclic_offset_mass (p : State n) (a : Fin n) :
    (∑ i : Fin n, (cyclicOffset p a i : ℤ))=(n : ℤ)*height p a :=
  offset_difference_mass p a









theorem rank_surplus_nonnegative (p : State n) (a : Fin n)
    (hmin : ∀ b, height p a ≤ height p b) (t : ℕ) (ht : t ≤ n) :
    0 ≤ rankSurplus p a t := by
  have hh := minimum_height_ranks p a hmin t ht
  unfold rankSurplus
  omega

theorem above_threshold_card (r : Fin n) :
    (∑ t : Fin n, if r.val < t.val then (1 : ℤ) else 0)=(n : ℤ)-1-(r : ℤ) := by
  have he : Finset.univ.filter (fun t : Fin n => r.val < t.val)=Finset.Ioi r := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi,Fin.lt_def]
  have hc : (Finset.univ.filter (fun t : Fin n => r.val < t.val)).card=n-1-r.val := by
    rw [he,Fin.card_Ioi]
  have hsum : (∑ t : Fin n, if r.val < t.val then (1 : ℤ) else 0)=
      ((Finset.univ.filter (fun t : Fin n => r.val < t.val)).card : ℤ) := by simp
  rw [hsum,hc]
  have hh := r.isLt
  omega

theorem below_count_sum (p : State n) (a : Fin n) :
    (∑ t : Fin n, (belowCount p a t.val : ℤ))=(n : ℤ)*((n : ℤ)-1-height p a) := by
  simp only [belowCount,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [Finset.sum_comm]
  simp_rw [above_threshold_card]
  rw [Finset.sum_sub_distrib,cyclic_offset_mass]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Exact total rank surplus. In the remaining height cases it is at most 2n. -/
theorem rank_surplus_sum (p : State n) (a : Fin n) :
    2*(∑ t : Fin n, rankSurplus p a t.val)=
      (n : ℤ)*((n : ℤ)-1-2*height p a) := by
  simp only [rankSurplus,Finset.sum_sub_distrib]
  rw [below_count_sum]
  have htri : 2*(∑ t : Fin n, (t : ℤ))=(n : ℤ)*((n : ℤ)-1) := by
    rw [Fin.sum_univ_eq_sum_range]
    exact LX.Core.FiniteCoordinates.range_sum_twice n
  nlinarith










end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.AffineLift
variable {n : ℕ} [NeZero n]

theorem cyclic_offset_normalized (p : State n) (a i : Fin n) :
    cyclicOffset p a i=permutation p a i-i := by
  unfold cyclicOffset
  change p i-i-(p a-a)=p i+(a-p a)-i
  abel










end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.AffineLift LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

theorem offset_zero_iff_source_fixed (p : State n) (a i : Fin n) :
    cyclicOffset p a i=0 ↔ permutation p a i=i := by
  rw [cyclic_offset_normalized,sub_eq_zero]









end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
 theorem _root_.LX.UploadHelpers.MinimumHeightMultiplicity.rank_bonus_sum (f : ℕ) (hf : 0 < f) (hfn : f ≤ n) :
    2*(∑ t : Fin n,if 0 < t.val ∧ t.val < f then (f : ℤ)-t.val-1 else 0)=
      ((f : ℤ)-1)*(f-2) := by
  let B := fun k : ℕ => if 0 < k ∧ k < f then (f : ℤ)-k-1 else 0
  have hsum : (∑ t : Fin n,B t.val)=∑ k ∈ Finset.range f,B k := by
    rw [Fin.sum_univ_eq_sum_range]
    symm
    apply Finset.sum_subset (Finset.range_mono hfn)
    intro k _ hk
    have hk' : ¬k < f := by simpa only [Finset.mem_range] using hk
    simp [B,hk']
  change 2*(∑ t : Fin n,B t.val)=_
  rw [hsum]
  have hp : (∑ k ∈ Finset.range f,B k)=
      (f : ℤ)*((f : ℤ)-1)-(∑ k ∈ Finset.range f,(k : ℤ))-((f : ℤ)-1) := by
    calc
      _ = ∑ k ∈ Finset.range f,
          ((((f : ℤ)-1)-(k : ℤ))-(if k=0 then (f : ℤ)-1 else 0)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        dsimp only [B]
        by_cases hz : k=0
        · subst k; simp
        · rw [ite_eq_left ⟨by omega,hk'⟩,ite_eq_right hz]; ring
      _ = _ := by simp [Finset.sum_sub_distrib,hf]; ring
  rw [hp]
  have ht := LX.Core.FiniteCoordinates.range_sum_twice f
  nlinarith













end LX.AnchoredPhases

end

namespace LX.AnchoredPhases
end LX.AnchoredPhases
open LX
open LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

/-- A large fixed fiber forces quadratically many additional minimum-height
offsets. Its whole rank-surplus contribution is retained in the count. -/
theorem solution (p : State n) (a : Fin n)
    (hmin : ∀ b,height p a ≤ height p b) (hn : n=2*height p a+2) :
    (n : ℤ)+(((fixedPositions (permutation p a)).card : ℤ)-1)*
        (((fixedPositions (permutation p a)).card : ℤ)-2) ≤
      2*((Finset.univ.filter (fun t : Fin n => rankSurplus p a t.val=0)).card : ℤ) := by
  classical
  let f := (fixedPositions (permutation p a)).card
  have hf : 0 < f := Finset.card_pos.mpr
    ⟨a,(mem_fixedPositions _ _).mpr (permutation_anchor p a)⟩
  have hfn : f ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hbelow (t : ℕ) (ht : 0 < t) : f ≤ belowCount p a t := by
    apply Finset.card_le_card
    intro i hi
    have hz := (offset_zero_iff_source_fixed p a i).mpr ((mem_fixedPositions _ _).mp hi)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hz,Fin.val_zero]
    exact ht
  have hp : (∑ t : Fin n,if rankSurplus p a t.val=0 then (0 : ℤ) else 1)+
      (∑ t : Fin n,if 0 < t.val ∧ t.val < f then (f : ℤ)-t.val-1 else 0) ≤
        ∑ t : Fin n,rankSurplus p a t.val := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    have hnonneg := rank_surplus_nonnegative p a hmin t.val (Nat.le_of_lt t.isLt)
    by_cases ht : 0 < t.val ∧ t.val < f
    · have hb := hbelow t.val ht.1
      have hne : rankSurplus p a t.val ≠ 0 := by unfold rankSurplus; omega
      rw [ite_eq_right hne,ite_eq_left ht]
      unfold rankSurplus
      omega
    · rw [ite_eq_right ht,add_zero]
      split_ifs <;> omega
  have hcomp : (∑ t : Fin n,if rankSurplus p a t.val=0 then (0 : ℤ) else 1)=
      (n : ℤ)-(Finset.univ.filter (fun t : Fin n => rankSurplus p a t.val=0)).card := by
    have he (t : Fin n) : (if rankSurplus p a t.val=0 then (0 : ℤ) else 1)=
        1-(if rankSurplus p a t.val=0 then 1 else 0) := by split_ifs <;> norm_num
    simp_rw [he]
    simp [Finset.sum_sub_distrib]
  rw [hcomp] at hp
  have hb := _root_.LX.UploadHelpers.MinimumHeightMultiplicity.rank_bonus_sum f hf hfn
  have hs := rank_surplus_sum p a
  have hn' : (n : ℤ)=2*(height p a : ℤ)+2 := by exact_mod_cast hn
  change (n : ℤ)+((f : ℤ)-1)*(f-2) ≤ _
  nlinarith
