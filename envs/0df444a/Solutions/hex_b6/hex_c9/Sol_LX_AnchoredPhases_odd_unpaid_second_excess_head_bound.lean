-- Prove2me | solution 1 for LX.AnchoredPhases.odd_unpaid_second_excess_head_bound
-- status  : ACCEPTED   (prove)
-- author  : @chaos-ghost
-- created : 2026-11-02T20:57:22.128129+00:00
-- url     : https://prove2.me/submissions/8121077c-719a-4a1b-854c-1337fc7e9c65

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
import Definitions.hex_af.hex_a9.Def_LX_AffineScan
import Definitions.hex_d3.hex_5f.Def_LX_AnchorReserveRigidity
import Definitions.hex_f4.hex_61.Def_LX_AnchoredPhases
import Definitions.hex_af.hex_12.Def_LX_BackwardDepth
import Definitions.hex_27.hex_28.Def_LX_ClockwiseLiftCount
import Definitions.hex_6d.hex_11.Def_LX_FiniteCrossPairCount
import Definitions.hex_15.hex_d4.Def_LX_FiniteCutLoad
import Definitions.hex_ef.hex_95.Def_LX_FiniteDescentRank
import Definitions.hex_aa.hex_b9.Def_LX_FiniteInversionBalance
import Definitions.hex_7f.hex_1a.Def_LX_FiniteWindow
import Definitions.hex_4b.hex_9c.Def_LX_FiniteWindowInversions
import Definitions.hex_b6.hex_b9.Def_LX_FixedCountReflection
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_68.hex_5b.Def_LX_InversionSet
import Definitions.hex_28.hex_a9.Def_LX_LowOffsetDropBudget
import Definitions.hex_31.hex_13.Def_LX_MinimumHeightRanks
import Definitions.hex_b0.hex_07.Def_LX_MinimumOffsetCount
import Definitions.hex_0f.hex_da.Def_LX_OddPairedHigherPayment
import Definitions.hex_42.hex_91.Def_LX_OddWideCutCount
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_bf.hex_2c.Def_LX_ScanInversions
import Definitions.hex_15.hex_67.Def_LX_SecondExcess
import Definitions.hex_6b.hex_1c.Def_LX_StrictBandInversionCapacity
import Definitions.hex_ed.hex_38.Def_LX_SymmetricWordMetric
import Definitions.hex_0f.hex_d9.Def_LX_WordMetric
import Definitions.hex_5b.hex_41.Def_LX_ZeroGapInversionTerms
import Theorems.hex_c5.hex_9a.Thm_LX_AffineScan_exists_depth_extreme
import Theorems.hex_62.hex_71.Thm_LX_AnchoredPhases_aligned_anchor_prefix_gap_zero_word
import Theorems.hex_36.hex_be.Thm_LX_AnchoredPhases_last_offset_source
import Theorems.hex_ea.hex_ff.Thm_LX_AnchoredPhases_lower_offset_drop_bound
import Theorems.hex_ce.hex_7d.Thm_LX_AnchoredPhases_minimum_unpaid_positive_backward
import Theorems.hex_3c.hex_eb.Thm_LX_AnchoredPhases_odd_full_terminal_threshold
import Theorems.hex_60.hex_a8.Thm_LX_AnchoredPhases_odd_unpaid_head_terminal_zero_high
import Theorems.hex_92.hex_9a.Thm_LX_AnchoredPhases_paired_aligned_early_low_depth
import Theorems.hex_ba.hex_5e.Thm_LX_AnchoredPhases_reanchor_height
import Theorems.hex_39.hex_1b.Thm_LX_AnchoredPhases_second_excess_count
import Theorems.hex_f0.hex_3f.Thm_LX_AnchoredPhases_small_gap_minimum_conjecture_word
import Theorems.hex_0c.hex_82.Thm_LX_AnchoredPhases_unpaid_minimum_offset_count
import Theorems.hex_74.hex_46.Thm_LX_AnchoredPhases_zero_surplus_count_le_minimum_offsets
import Theorems.hex_73.hex_49.Thm_LX_Core_FiniteCuts_cycle_descending_count_lt_support
import Theorems.hex_41.hex_3f.Thm_LX_Core_FiniteCuts_displacement_mass_eq_twice_leftDepth
import Theorems.hex_4c.hex_d3.Thm_LX_Core_FiniteCuts_finite_depth_rank
import Theorems.hex_39.hex_1f.Thm_LX_Core_FiniteCuts_inversion_row_balance
import Theorems.hex_41.hex_81.Thm_LX_Core_FiniteCuts_shifted_balanced_descending_count
import Theorems.hex_96.hex_7f.Thm_LX_Core_FiniteCuts_sum_upper_sym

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
namespace LX.FiniteDropBudget
end LX.FiniteDropBudget
namespace LX.ForwardCarrier
end LX.ForwardCarrier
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

theorem lift_residue {p : State n} {c : ℤ} {d : Fin n → ℤ}
    (hd : IsLift p c d) (i : Fin n) :
    i + (d i : Fin n) = p.symm i + (c : Fin n) := by
  have h := cast_eq_of_modEq (hd.2 i)
  simpa using h


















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
/-! Literal LX.Core execution with an integer cursor and integer positions of every
named token. The position log records winding, including exchanges at the seam.
Its residues are proved to agree with the finite physical permutation. -/
namespace LX.Core.LiftedModel
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing



variable {n : ℕ} [NeZero n]
































theorem cast_eq_iff_modEq (a b : ℤ) :
    (a : Fin n) = (b : Fin n) ↔ Int.ModEq (n : ℤ) a b := by
  constructor
  · intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_intCast] at hh
    have hi := congrArg (fun k : ℕ => (k : ℤ)) hh
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a hn0),
      Int.toNat_of_nonneg (Int.emod_nonneg b hn0)] at hi
    exact hi
  · exact AffineLift.cast_eq_of_modEq




end LX.Core.LiftedModel

end

section
/-! Integer division is determined by lower and upper quotient bounds.
This arithmetic identity is used in the finite-coordinate estimates. -/
namespace LX.Core.PeriodicBuffer

theorem quotient_eq_of_bounds {M x q : ℤ} (hM : 0 < M)
    (hlo : q*M ≤ x) (hhi : x < (q+1)*M) : x/M = q := by
  have ha := (Int.le_ediv_iff_mul_le hM).mpr hlo
  have hb := (Int.ediv_lt_iff_lt_mul hM).mpr hhi
  omega


end LX.Core.PeriodicBuffer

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
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}

theorem cycle_support_card_sum (p : State n) :
    ∑ q ∈ p.cycleFactorsFinset, q.support.card=p.support.card := by
  classical
  obtain ⟨l,hn,heq⟩ := p.cycleFactorsFinset.exists_list_nodup_eq
  have h := (Equiv.Perm.cycleFactorsFinset_eq_list_toFinset hn).mp heq.symm
  have hc := Equiv.Perm.card_support_prod_list_of_pairwise_disjoint h.2.1
  rw [h.2.2] at hc
  rw [← heq, List.sum_toFinset _ hn]
  exact hc.symm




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



theorem descending_positions_mul (p q : State n) (h : p.Disjoint q) :
    descendingPositions (p*q) = descendingPositions p ∪ descendingPositions q := by
  ext i
  simp only [Finset.mem_union, mem_descendingPositions]
  rcases h i with hi | hi
  · have hm : (p*q) i = q i := by rw [h.commute.eq]; simp [hi]
    rw [hm,hi]
    omega
  · have hm : (p*q) i = p i := by simp [hi]
    rw [hm,hi]
    omega

theorem descending_positions_disjoint (p q : State n) (h : p.Disjoint q) :
    Disjoint (descendingPositions p) (descendingPositions q) := by
  apply Finset.disjoint_left.mpr
  intro i hp hq
  have hp := (mem_descendingPositions p i).mp hp
  have hq := (mem_descendingPositions q i).mp hq
  rcases h i with hi | hi
  · rw [hi] at hp; omega
  · rw [hi] at hq; omega

theorem descending_count_mul (p q : State n) (h : p.Disjoint q) :
    (descendingPositions (p*q)).card =
      (descendingPositions p).card + (descendingPositions q).card := by
  rw [descending_positions_mul p q h,
    Finset.card_union_of_disjoint (descending_positions_disjoint p q h)]

@[simp] theorem descending_positions_one : descendingPositions (1 : State n) = ∅ := by
  ext i
  simp

theorem descending_count_list_prod (l : List (State n)) (h : l.Pairwise Equiv.Perm.Disjoint) :
    (descendingPositions l.prod).card = (l.map (fun p => (descendingPositions p).card)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp h
    have hd : p.Disjoint l.prod := Equiv.Perm.disjoint_prod_right l hp
    simpa using (descending_count_mul p l.prod hd).trans (by rw [ih hl])

theorem descending_count_cycle_sum (p : State n) :
    (descendingPositions p).card = ∑ q ∈ p.cycleFactorsFinset, (descendingPositions q).card := by
  classical
  obtain ⟨l,hn,heq⟩ := p.cycleFactorsFinset.exists_list_nodup_eq
  have h := (Equiv.Perm.cycleFactorsFinset_eq_list_toFinset hn).mp heq.symm
  rw [← heq, List.sum_toFinset _ hn, ← descending_count_list_prod l h.2.1, h.2.2]



/-- Each cycle contributes at least one position that does not move left. -/
theorem descending_count_add_cycles_le_support (p : State n) :
    (descendingPositions p).card + p.cycleFactorsFinset.card ≤ p.support.card := by
  classical
  have h : ∑ q ∈ p.cycleFactorsFinset, ((descendingPositions q).card+1) ≤
      ∑ q ∈ p.cycleFactorsFinset, q.support.card := by
    apply Finset.sum_le_sum
    intro q hq
    exact cycle_descending_count_lt_support (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hq).1
  simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← descending_count_cycle_sum, cycle_support_card_sum] using h

/-- The finite depth bound with the left-moving position count needed by the strict-band cap. -/
theorem finite_depth_descending (p : State n) :
    (inversionNumber p : ℤ) + ((descendingPositions p).card : ℤ) ≤
      ∑ i : Fin n, |_root_.LX.Core.FiniteCuts.displacement p i| := by
  have hr := finite_depth_rank p
  have hc : ((descendingPositions p).card : ℤ) + (p.cycleFactorsFinset.card : ℤ) ≤
      (p.support.card : ℤ) := by exact_mod_cast descending_count_add_cycles_le_support p
  omega





/-- This is the finite input `2 dep - I ≥ #D` to the affine capacity identity. -/
theorem leftDepth_inversion_deficit (p : State n) :
    ((descendingPositions p).card : ℤ) ≤ 2*leftDepth p-(inversionNumber p : ℤ) := by
  have h := finite_depth_descending p
  rw [displacement_mass_eq_twice_leftDepth] at h
  omega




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

theorem clockwise_representative_unique (p : State n) (g : Fin n → ℤ)
    (hb : ∀ i : Fin n, (i : ℤ) ≤ g i ∧ g i < (i : ℤ)+n)
    (hm : ∀ i : Fin n, Int.ModEq (n : ℤ) (g i) (p i : ℤ)) :
    g = clockwiseRepresentative p := by
  funext i
  have h := ((hm i).trans (clockwise_representative_modEq p i).symm).sub_right (i : ℤ)
  have hg := hb i
  have hc := clockwise_representative_bounds p i
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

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

theorem sum_inversion_indicator (p : State n) :
    (∑ i, ∑ j, inversionIndicator p i j)=(inversionNumber p : ℤ) := by
  simp only [inversionNumber, inversionIndicator, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]





theorem sum_descending_indicator (p : State n) :
    (∑ i, descendingIndicator p i)=((descendingPositions p).card : ℤ) := by
  unfold descendingIndicator
  rw [← Finset.sum_filter]
  simp [descendingPositions]

theorem weighted_displacement_eq_leftDepth (p : State n) :
    (∑ i, descendingIndicator p i*((i : ℤ)-(p i : ℤ)))=leftDepth p := by
  simp only [leftDepth, descendingPositions, Finset.sum_filter, descendingIndicator,
    ite_mul, one_mul, zero_mul]

/-- Internal inversions cancel when row balances are summed over left-moving positions. -/
theorem weighted_inversion_balance (p : State n) :
    (∑ i, ∑ j, inversionIndicator p i j*(descendingIndicator p j-descendingIndicator p i))=
      leftDepth p := by
  simp_rw [mul_sub]
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => inversionIndicator p i j*descendingIndicator p j)]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, inversion_row_balance, mul_comm]
  exact weighted_displacement_eq_leftDepth p



end LX.Core.FiniteCuts

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}





/-- There are |D|(n-|D|) unordered pairs with exactly one endpoint in D. -/
theorem sum_cross_pair_indicator (p : State n) :
    (∑ i, ∑ j, crossPairIndicator p i j)=
      ((descendingPositions p).card : ℤ)*((n : ℤ)-(descendingPositions p).card) := by
  unfold crossPairIndicator
  rw [sum_upper_sym (fun i j => descendingIndicator p i*(1-descendingIndicator p j))
    (fun i => by unfold descendingIndicator; split_ifs <;> norm_num)]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_descending_indicator, Finset.sum_sub_distrib,
    sum_descending_indicator]
  simp


end LX.Core.FiniteCuts

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ} [NeZero n]

theorem clockwise_pair_quotient (p : State n) (i j : Fin n) :
    (clockwiseRepresentative p j-clockwiseRepresentative p i)/(n : ℤ)=
      (if (p j).val < (p i).val then (-1 : ℤ) else 0)+
        descendingIndicator p j-descendingIndicator p i := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hi := (p i).isLt
  have hj := (p j).isLt
  unfold clockwiseRepresentative descendingIndicator
  split_ifs <;> apply PeriodicBuffer.quotient_eq_of_bounds hn <;> omega

/-- The affine pair contribution is a finite inversion, plus a cross-pair
charge, minus twice the weighted finite inversion correction. -/
theorem clockwise_inversion_term (p : State n) (i j : Fin n) :
    (ZeroGap.inversionTerm (clockwiseRepresentative p) i j : ℤ)=
      inversionIndicator p i j+crossPairIndicator p i j-
        2*(inversionIndicator p i j*(descendingIndicator p j-descendingIndicator p i)) := by
  by_cases hij : i < j
  · rw [ZeroGap.inversionTerm, if_pos hij, clockwise_pair_quotient]
    unfold inversionIndicator crossPairIndicator descendingIndicator
    have hijval : i.val < j.val := hij
    simp only [if_pos hij]
    split_ifs <;> norm_num <;> omega
  · have hnot : ¬i.val < j.val := hij
    simp [ZeroGap.inversionTerm, inversionIndicator, crossPairIndicator, hij, hnot]

/-- Formula (24), first for the canonical clockwise representative of any permutation. -/
theorem clockwise_inversion_count (p : State n) :
    (LiftedModel.inversionCount (clockwiseRepresentative p) : ℤ)=
      ((descendingPositions p).card : ℤ)*((n : ℤ)-(descendingPositions p).card)+
        (inversionNumber p : ℤ)-2*leftDepth p := by
  have hcast : (LiftedModel.inversionCount (clockwiseRepresentative p) : ℤ)=
      ∑ i, ∑ j, (ZeroGap.inversionTerm (clockwiseRepresentative p) i j : ℤ) := by
    simp only [LiftedModel.inversionCount, ZeroGap.inversionTerm, Nat.cast_sum]
  rw [hcast]
  simp_rw [clockwise_inversion_term, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [sum_inversion_indicator, sum_cross_pair_indicator, weighted_inversion_balance]
  ring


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
namespace LX.AffineScan
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]









/-- A lower displacement bound controls every token's backward exchanges. -/
theorem backward_depth_le_strip {p : State n} {c : ℤ} {d : Fin n → ℤ}
    (hd : LX.Core.AffineLift.IsLift p c d) (h : ℤ) (hlo : ∀ i, -h ≤ d i) (i : Fin n) :
    (backwardDepth d i : ℤ) ≤ h := by
  obtain ⟨a,hmax,he⟩ := exists_depth_extreme hd
  have hh : (backwardDepth d i : ℤ) ≤ backwardDepth d a := by exact_mod_cast hmax i
  have := hlo a
  omega




end LX.AffineScan

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]



theorem shifted_lift_permutation_modEq {p : State n} {c : ℤ} {d : Fin n → ℤ}
    (hd : AffineLift.IsLift p c d) (h : ℤ) (i : Fin n) :
    Int.ModEq (n : ℤ) ((i : ℤ)+d i+h) (shiftedLiftPermutation p c h i : ℤ) := by
  apply (LiftedModel.cast_eq_iff_modEq _ _).mp
  have hi := AffineLift.lift_residue hd i
  simp only [Int.cast_add, Int.cast_natCast, Fin.cast_val_eq_self]
  change i+(d i : Fin n)+(h : Fin n)=p.symm i+((c+h : ℤ) : Fin n)
  rw [Int.cast_add, hi, add_assoc]

/-- Translating all endpoints does not change the affine inversion price. -/
theorem inversion_count_translate (F : Fin n → ℤ) (h : ℤ) :
    LiftedModel.inversionCount (fun i => F i+h)=LiftedModel.inversionCount F := by
  simp only [LiftedModel.inversionCount, add_sub_add_right_eq_sub]

/-- Formula (24) for the actual input lift; the finite permutation is derived from it. -/
theorem shifted_lift_inversion_formula {p : State n} {c : ℤ} {d : Fin n → ℤ}
    (hd : AffineLift.IsLift p c d) (h : ℤ)
    (hband : ∀ i, 0 ≤ d i+h ∧ d i+h < (n : ℤ)) :
    (LiftedModel.inversionCount (fun i : Fin n => (i : ℤ)+d i) : ℤ)=
      h*((n : ℤ)-h)+(inversionNumber (shiftedLiftPermutation p c h) : ℤ)-
        2*leftDepth (shiftedLiftPermutation p c h) := by
  let q := shiftedLiftPermutation p c h
  have hmod := shifted_lift_permutation_modEq hd h
  have heq : (fun i : Fin n => (i : ℤ)+d i+h)=clockwiseRepresentative q :=
    clockwise_representative_unique q _
      (fun i => by have := hband i; omega) hmod
  have hc := shifted_balanced_descending_count q d h hd.1 hband hmod
  have hf := clockwise_inversion_count q
  rw [← heq, inversion_count_translate, hc] at hf
  exact hf

/-- The non-strict capacity bound, with an arbitrary valid strip shift. -/
theorem shifted_lift_inversion_capacity {p : State n} {c : ℤ} {d : Fin n → ℤ}
    (hd : AffineLift.IsLift p c d) (h : ℤ)
    (hband : ∀ i, 0 ≤ d i+h ∧ d i+h < (n : ℤ)) :
    (LiftedModel.inversionCount (fun i : Fin n => (i : ℤ)+d i) : ℤ) ≤
      h*((n : ℤ)-h-1) := by
  have hf := shifted_lift_inversion_formula hd h hband
  have hc := shifted_balanced_descending_count (shiftedLiftPermutation p c h) d h
    hd.1 hband (shifted_lift_permutation_modEq hd h)
  have hr := leftDepth_inversion_deficit (shiftedLiftPermutation p c h)
  rw [hc] at hr
  nlinarith





end LX.Core.FiniteCuts

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.Core.FiniteCuts LX.AffineScan
variable {n : ℕ} [NeZero n]











theorem displacement_balance (p : State n) (a : Fin n) : ∑ i, _root_.LX.AnchoredPhases.displacement p a i = 0 := by
  unfold _root_.LX.AnchoredPhases.displacement
  rw [Finset.sum_sub_distrib, clockwise_representative_mass]
  simp [height]

theorem displacement_band (p : State n) (a i : Fin n) :
    0 ≤ _root_.LX.AnchoredPhases.displacement p a i + height p a ∧ _root_.LX.AnchoredPhases.displacement p a i + height p a < (n : ℤ) := by
  have h := clockwise_representative_bounds (permutation p a) i
  unfold _root_.LX.AnchoredPhases.displacement
  omega





/-- The candidate is a balanced lift of the original permutation, not an abstract strip. -/
theorem is_lift (p : State n) (a : Fin n) :
    LX.Core.AffineLift.IsLift p.symm (phase p a) (_root_.LX.AnchoredPhases.displacement p a) := by
  refine ⟨displacement_balance p a, ?_⟩
  intro i
  have hq : Int.ModEq (n : ℤ) (permutation p a i : ℤ)
      ((p i : ℤ)+(a : ℤ)-(p a : ℤ)) := by
    apply (LX.Core.LiftedModel.cast_eq_iff_modEq _ _).mp
    simp [permutation, Int.cast_sub, Int.cast_add, add_sub_assoc]
  have hm := ((clockwise_representative_modEq (permutation p a) i).trans hq).sub_right (height p a : ℤ)
  change Int.ModEq (n : ℤ) ((i : ℤ)+_root_.LX.AnchoredPhases.displacement p a i) ((p i : ℤ)+phase p a)
  convert hm using 1 <;> simp only [_root_.LX.AnchoredPhases.displacement, phase] <;> ring

/-- The same height controls the exchanges and the largest number of backward moves. -/
theorem candidate_price_components (p : State n) (a : Fin n) :
    (inversions (_root_.LX.AnchoredPhases.displacement p a) : ℤ) ≤ (height p a : ℤ)*(n-height p a-1) ∧
      ∀ i, (backwardDepth (_root_.LX.AnchoredPhases.displacement p a) i : ℤ) ≤ height p a := by
  constructor
  · have h := shifted_lift_inversion_capacity (is_lift p a) (height p a : ℤ) (displacement_band p a)
    exact h
  · intro i
    apply backward_depth_le_strip (is_lift p a) (height p a : ℤ)
    intro j
    have h := (displacement_band p a j).1
    omega










end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.AffineLift
variable {n : ℕ} [NeZero n]



theorem anchor_reserve_nonneg (p : State n) (a : Fin n) : 0 ≤ anchorReserve p a := by
  have hh := (candidate_price_components p a).1
  unfold anchorReserve
  omega
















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
open LX.AffineScan LX.Core.FiniteCuts LX.Core.AffineLift
variable {n : ℕ} [NeZero n]





/-- Choose a least gap in a prescribed height class and terminal range.
The fallback is irrelevant when that class is empty. -/
theorem exists_least_gap_above (p : State n) (h J : ℕ) :
    ∃ b : Fin n,∀ c,height p c=h → J ≤ (c-p c).val →
      height p b=h ∧ J ≤ (b-p b).val ∧ (b-p b).val ≤ (c-p c).val := by
  classical
  let S := Finset.univ.filter fun c : Fin n => height p c=h ∧ J ≤ (c-p c).val
  by_cases hs : S.Nonempty
  · obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S (fun c => (c-p c).val) hs
    have hb' := (Finset.mem_filter.mp hb).2
    exact ⟨b,fun c hc hg => ⟨hb'.1,hb'.2,hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hg⟩)⟩⟩
  · exact ⟨0,fun c hc hg => False.elim (hs ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hg⟩⟩)⟩





end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]



theorem mem_minimum_raw_offsets (p : State n) (h : ℕ) (t : Fin n) :
    t ∈ minimumRawOffsets p h ↔ ∃ b : Fin n,height p b=h ∧ p b-b=t := by
  simp only [minimumRawOffsets,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]






end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

theorem equal_raw_offset_height (p : State n) (a b : Fin n)
    (he : p a-a=p b-b) : height p a=height p b := by
  have hp : permutation p a=permutation p b := by
    apply Equiv.ext
    intro i
    change p i+(a-p a)=p i+(b-p b)
    linear_combination -he
  simp only [height,hp]







end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]



/-- Every unpaid odd minimum phase, except the head phase itself, has a
gap beyond the entire terminal half-window. -/
theorem odd_unpaid_nonhead_minimum_gap (p : State n) (a b : Fin n)
    (hn : n=2*height p a+3) (hh : 2 ≤ height p a)
    (hmin : ∀ c,height p a ≤ height p c) (hb : height p b=height p a)
    (hhead : p 0 ≠ p b-b)
    (hunpaid : ¬ ∃ w : List Letter,p*eval w=1 ∧
      4*(w.length : ℤ) ≤ 3*(n : ℤ)^2-8*n+9) :
    height p a+3 < (b-p b).val := by
  by_contra hnot
  obtain ⟨c,hraw,hch,_,hlast⟩ := last_offset_source p b
  have hc : height p c=height p a := hch.trans hb
  have hgap : c-p c=b-p b := by linear_combination -hraw
  have hr := anchor_reserve_nonneg p c
  obtain ⟨w,hw,hprice⟩ := small_gap_minimum_conjecture_word p c 1 (by omega) (by omega)
    (by omega) (fun d => by rw [hc]; exact hmin d)
    (fun heq => hhead (heq.trans hraw)) hlast (by rw [hgap]; omega)
  exact hunpaid ⟨w,hw,by omega⟩



end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

/-- Two aligned higher phases pay the larger terminal gap, independently
of the rank peak or the total next-depth count. -/
theorem odd_paired_higher_conjecture_word (p : State n) (a b : Fin n)
    (hn : n=2*height p a+1) (hh : 2 ≤ height p a)
    (hheight : height p b=height p a)
    (hheada : p 0 ≠ p a-a) (hheadb : p 0 ≠ p b-b)
    (hlasta : ∀ i : Fin n,p i-i=p a-a → i.val ≤ a.val)
    (hlastb : ∀ i : Fin n,p i-i=p b-b → i.val ≤ b.val)
    (hfa : a.val+(-p a).val=(a-p a).val)
    (hfb : b.val+(-p b).val=(b-p b).val)
    (hgb : 0 < (b-p b).val) (hgap : (b-p b).val < (a-p a).val)
    (hpay : ((a-p a).val : ℤ)-anchorReserve p a ≤ (height p a : ℤ)+2) :
    ∃ w : List Letter,p*eval w=1 ∧
      4*(w.length : ℤ) ≤ 3*(n : ℤ)^2-8*n+9 := by
  obtain ⟨i,hi,hbound⟩ := paired_aligned_early_low_depth p a b hh hheight hheada hheadb
    hlasta hlastb hfa hfb hgb hgap
  obtain ⟨w,hw,_,hprice⟩ := aligned_anchor_prefix_gap_zero_word p a hh (by omega)
    hheada hlasta i hi (by omega)
  have hn' : (n : ℤ)=2*(height p a : ℤ)+1 := by exact_mod_cast hn
  have hfin : (a.val : ℤ)+((-p a).val : ℤ)=((a-p a).val : ℤ) := by exact_mod_cast hfa
  unfold anchorReserve at hpay
  refine ⟨w,hw,?_⟩
  nlinarith only [hprice,hpay,hn',hfin]



theorem odd_unpaid_aligned_terminal_unique (p : State n) (h : ℕ)
    (hn : n=2*h+3) (hh : 1 ≤ h)
    (hunpaid : ¬ ∃ w : List Letter,p*eval w=1 ∧
      4*(w.length : ℤ) ≤ 3*(n : ℤ)^2-8*n+9)
    (a b : Fin n) (ha : HigherAlignedTerminal p h a) (hb : HigherAlignedTerminal p h b) :
    p a-a=p b-b := by
  have hle (c d : Fin n) (hc : HigherAlignedTerminal p h c) (hd : HigherAlignedTerminal p h d) :
      (c-p c).val ≤ (d-p d).val := by
    by_contra hnot
    have hr := anchor_reserve_nonneg p c
    have hch := hc.1
    have hdh := hd.1
    exact hunpaid (odd_paired_higher_conjecture_word p c d (by omega) (by omega) (by omega)
      hc.2.1 hd.2.1 hc.2.2.1 hd.2.2.1 hc.2.2.2.1 hd.2.2.2.1
      hd.2.2.2.2.1 (by omega) (by have := hc.2.2.2.2.2; omega))
  have hab := hle a b ha hb
  have hba := hle b a hb ha
  have he : a-p a=b-p b := Fin.ext (by omega)
  linear_combination -he

theorem exists_unpaid_aligned_terminal_source (p : State n) (h : ℕ)
    (hn : n=2*h+3) (hh : 1 ≤ h)
    (hunpaid : ¬ ∃ w : List Letter,p*eval w=1 ∧
      4*(w.length : ℤ) ≤ 3*(n : ℤ)^2-8*n+9) :
    ∃ z : Fin n,∀ a,HigherAlignedTerminal p h a → p a-a=p z-z := by
  classical
  by_cases hex : ∃ z,HigherAlignedTerminal p h z
  · obtain ⟨z,hz⟩ := hex
    exact ⟨z,fun a ha => odd_unpaid_aligned_terminal_unique p h hn hh hunpaid a z ha hz⟩
  · exact ⟨0,fun a ha => False.elim (hex ⟨a,ha⟩)⟩



end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open Classical
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

 theorem _root_.LX.UploadHelpers.OddWideCutCount.raw_gap_value (p : State n) (b : Fin n) (hg : 0 < (b-p b).val) :
    (p b-b).val=n-(b-p b).val := by
  have he : p b-b= -(b-p b) := by ring
  rw [he,Fin.val_neg,ite_eq_right (Fin.ne_of_val_ne (by simpa using Nat.ne_of_gt hg))]





















end LX.AnchoredPhases

end

namespace LX.AnchoredPhases
end LX.AnchoredPhases
open LX
open LX.AnchoredPhases
open Classical
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

/-- Each unit left by the complete window count requires an actual
exception: the minimum-head predecessor and an aligned higher phase. -/
theorem solution (p : State n) (a : Fin n)
    (hn : n=2*height p a+3) (hh : 2 ≤ height p a)
    (hmin : ∀ c,height p a ≤ height p c)
    (hunpaid : ¬ ∃ w : List Letter,p*eval w=1 ∧
      4*(w.length : ℤ) ≤ 3*(n : ℤ)^2-8*n+9) :
    secondExcess p a+2 ≤ ((if RelevantTerminalHead p (height p a) then 1 else 0 : ℕ) : ℤ)+
      ((if HeadPredecessorTerminal p (height p a) then 1 else 0 : ℕ) : ℤ)+
      ((if SmallerHigherAlignedTerminal p (height p a) then 1 else 0 : ℕ) : ℤ) := by
  classical
  let h := height p a
  let K := HeadPredecessorTerminal p h
  let J := ∃ b,HigherAlignedTerminal p h b
  let S := SmallerHigherAlignedTerminal p h
  let T := RelevantTerminalHead p h
  let ET : Finset (Fin n) := if T then {p 0} else ∅
  have hET : ET.card=(if T then 1 else 0) := by dsimp only [ET]; split_ifs <;> simp
  let EH : Finset (Fin n) := if K then {p 0-1} else ∅
  have hEH : EH.card=(if K then 1 else 0) := by dsimp only [EH]; split_ifs <;> simp
  change secondExcess p a+2 ≤ ((if T then 1 else 0 : ℕ) : ℤ)+
    ((if K then 1 else 0 : ℕ) : ℤ)+((if S then 1 else 0 : ℕ) : ℤ)
  let Z := Finset.univ.filter fun t : Fin n => rankSurplus p a t.val=0
  let P := Finset.univ.filter fun t : Fin n => 2 ≤ rankSurplus p a t.val
  let M := minimumRawOffsets p h
  let I := Finset.Icc 1 (h+3)
  let W := I.image (fun g : ℕ => -(g : Fin n))
  let B := P.image (fun t => p a-a+t)
  let Bad := B.erase 0
  have hZ : Z.card ≤ M.card := zero_surplus_count_le_minimum_offsets p a hmin
  have hunpaid' : ¬ ∃ w : List Letter,p*eval w=1 ∧
      4*(w.length : ℤ) ≤ 3*(n : ℤ)^2-8*n+12-3*(1 : ℕ) := by
    rintro ⟨w,hw,hprice⟩
    exact hunpaid ⟨w,hw,by omega⟩
  have hM : M.card ≤ h+1 := unpaid_minimum_offset_count p a 1 (by omega) (by omega) hh hmin hunpaid'
  have hB : B.card=P.card := Finset.card_image_of_injective _ (add_right_injective (p a-a))
  have hBad : Bad.card ≤ P.card := (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq hB
  have hWzero : (0 : Fin n) ∉ W := by
    intro hz
    obtain ⟨g,hg,hg0⟩ := Finset.mem_image.mp hz
    have hg' := Finset.mem_Icc.mp hg
    have he : (g : Fin n)=0 := neg_eq_zero.mp hg0
    have hv := congrArg Fin.val he
    rw [show (g : Fin n).val=g from Nat.mod_eq_of_lt (by omega),Fin.val_zero] at hv
    omega
  have hW : W.card=h+3 := by
    have he : W.card=I.card := by
      apply Finset.card_image_iff.mpr
      intro i hi j hj hij
      have hi' := Finset.mem_Icc.mp hi
      have hj' := Finset.mem_Icc.mp hj
      have hc : (i : Fin n)=(j : Fin n) := neg_injective hij
      have hv := congrArg Fin.val hc
      rw [show (i : Fin n).val=i from Nat.mod_eq_of_lt (by omega),
        show (j : Fin n).val=j from Nat.mod_eq_of_lt (by omega)] at hv
      exact hv
    rw [he]
    dsimp only [I]
    rw [Nat.card_Icc]
    omega
  have hheadBad (ht : p 0 ∈ M ∪ W) (hT : ¬ T) : p 0 ∈ Bad := by
    rcases Finset.mem_union.mp ht with htM | htW
    · obtain ⟨b,hb,hbr⟩ := (mem_minimum_raw_offsets p h (p 0)).mp htM
      have he : height p 0=h :=
        (equal_raw_offset_height p 0 b (by simpa using hbr.symm)).trans hb
      exact False.elim (hT (Or.inl he))
    · obtain ⟨g,hg,hgt⟩ := Finset.mem_image.mp htW
      have hg' := Finset.mem_Icc.mp hg
      have hgap : (-p 0).val=g := by
        rw [← hgt,neg_neg]
        exact Nat.mod_eq_of_lt (by omega)
      have hhlo : h+2 ≤ height p 0 := by
        have hmin0 := hmin 0
        by_contra hnot
        by_cases he : height p 0=h
        · exact hT (Or.inl he)
        · exact hT (Or.inr ⟨by omega,by omega,by omega⟩)
      have hr : 2 ≤ rankSurplus p a (p 0-(p a-a)).val := by
        have ht := reanchor_height p a 0
        simp only [cyclicOffset,sub_zero] at ht
        unfold rankSurplus
        omega
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_image.mpr ⟨p 0-(p a-a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,by ring⟩⟩
      intro he
      have hw : p 0 ∈ W := Finset.mem_image.mpr ⟨g,hg,hgt⟩
      exact hWzero (he ▸ hw)
  have hinterHead : M ∩ W ⊆ {p 0} := by
      intro t ht
      obtain ⟨htM,htW⟩ := Finset.mem_inter.mp ht
      obtain ⟨b,hb,hbt⟩ := (mem_minimum_raw_offsets p h t).mp htM
      obtain ⟨g,hg,hgt⟩ := Finset.mem_image.mp htW
      have hg' := Finset.mem_Icc.mp hg
      have hgap : (b-p b).val=g := by
        have he : b-p b=(g : Fin n) := by linear_combination -hbt+hgt
        rw [he]
        exact Nat.mod_eq_of_lt (by omega)
      have hhead : p 0=p b-b := by
        by_contra hnot
        have hc := odd_unpaid_nonhead_minimum_gap p a b hn hh hmin hb hnot hunpaid
        omega
      exact Finset.mem_singleton.mpr (hbt.symm.trans hhead.symm)
  have hinter : (M ∩ W).card ≤ 1 := by
    simpa only [Finset.card_singleton] using Finset.card_le_card hinterHead
  have hBadinter : Bad.card+(M ∩ W).card ≤ P.card := by
    by_cases hex : (M ∩ W).Nonempty
    · obtain ⟨t,ht⟩ := hex
      have ht0 : t=p 0 := Finset.mem_singleton.mp (hinterHead ht)
      have hheadM : p 0 ∈ M := ht0 ▸ (Finset.mem_inter.mp ht).1
      have hheadW : p 0 ∈ W := ht0 ▸ (Finset.mem_inter.mp ht).2
      obtain ⟨b,hb,hraw⟩ := (mem_minimum_raw_offsets _ _ _).mp hheadM
      have hheight : height p 0=height p a :=
        (equal_raw_offset_height p 0 b (by simpa using hraw.symm)).trans hb
      obtain ⟨g,hg,hgt⟩ := Finset.mem_image.mp hheadW
      have hg' := Finset.mem_Icc.mp hg
      have hgap : (-p 0).val=g := by
        rw [← hgt,neg_neg]
        exact Nat.mod_eq_of_lt (by omega)
      have hr := odd_unpaid_head_terminal_zero_high p a hn hh hheight (by omega) (by omega) hunpaid
      have hzB : (0 : Fin n) ∈ B := by
        apply Finset.mem_image.mpr
        refine ⟨-(p a-a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,?_⟩
        ring
      have hcard : Bad.card=P.card-1 := by dsimp only [Bad]; rw [Finset.card_erase_of_mem hzB,hB]
      have hpos : 0 < P.card := by rw [← hB]; exact Finset.card_pos.mpr ⟨0,hzB⟩
      omega
    · have hz : (M ∩ W).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hex)
      omega
  obtain ⟨z,hz⟩ := exists_unpaid_aligned_terminal_source p h hn (by omega) hunpaid
  let EA : Finset (Fin n) := if J then {p z-z} else ∅
  have hEA : EA.card=(if J then 1 else 0) := by dsimp only [EA]; split_ifs <;> simp
  have hpred (g : ℕ) (hg : g ∈ I) (he : -(g : Fin n)=p 0-1) (hheight : height p 0=height p a) : K := by
    have hg' := Finset.mem_Icc.mp hg
    have hval : (1-p 0).val=g := by
      have he' : (1-p 0 : Fin n)=(g : Fin n) := by linear_combination he
      rw [he']
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hheight,by omega,by omega⟩
  obtain ⟨c,hc⟩ := exists_least_gap_above p (h+1) 1
  have hwindow (g : ℕ) (hg : g ∈ I) := odd_full_terminal_threshold p a z g hn hh hmin hunpaid hz
    (Finset.mem_Icc.mp hg).1 (Finset.mem_Icc.mp hg).2
  have hexcess : secondExcess p a=(Z.card : ℤ)-P.card := by
    have he := second_excess_count p a hmin
    have hn' : (n : ℤ)=2*(height p a : ℤ)+3 := by exact_mod_cast hn
    change 2*secondExcess p a=2*(Z.card : ℤ)-2*P.card+_ at he
    rw [hn'] at he
    nlinarith only [he]
  by_cases hcgood : height p c=h+1 ∧ 1 ≤ (c-p c).val ∧ (c-p c).val ≤ h+3
  · let D := lowerOffsetDrops p (p c-c)
    let V := D.image (fun i => p i-i)
    let E : Finset (Fin n) := ((ET ∪ {p c-c}) ∪ EH) ∪ EA
    have hsub : M ∪ W ⊆ (Bad ∪ V) ∪ E := by
      intro t ht
      by_cases hex : t ∈ E
      · exact Finset.mem_union_right _ hex
      by_cases htBad : t ∈ Bad
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ htBad)
      have hth : t ≠ p 0 := by
        intro he
        by_cases hT : T
        · exact hex (by simp [E,ET,hT,he])
        · exact htBad (he ▸ hheadBad (he ▸ ht) hT)
      have htc : t ≠ p c-c := by intro he; exact hex (by simp [E,he])
      apply Finset.mem_union_left
      rcases Finset.mem_union.mp ht with htM | htW
      · obtain ⟨b,hb,hbt⟩ := (mem_minimum_raw_offsets p h t).mp htM
        have hgap := odd_unpaid_nonhead_minimum_gap p a b hn hh hmin hb
          (by rw [hbt]; exact Ne.symm hth) hunpaid
        have ht0 : p b-b ≠ 0 := by
          intro he
          have hv : b-p b=0 := by linear_combination -he
          rw [hv,Fin.val_zero] at hgap
          omega
        obtain ⟨i,hi,_,hib⟩ := minimum_unpaid_positive_backward p a b 1 (by omega) (by omega)
          hh hmin hb hunpaid' ht0 (by rwa [hbt])
        have hil : (p i-i).val < (p c-c).val := by
          rw [hib,_root_.LX.UploadHelpers.OddWideCutCount.raw_gap_value p b (by omega),_root_.LX.UploadHelpers.OddWideCutCount.raw_gap_value p c (by omega)]
          have := (b-p b).isLt
          have := (c-p c).isLt
          omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨hi,hil⟩,hib.trans hbt⟩)
      · have ht0 : t ≠ 0 := by intro he; exact hWzero (he ▸ htW)
        obtain ⟨g,hg,hgt⟩ := Finset.mem_image.mp htW
        rcases hwindow g hg with hhigh | hhead | hprev | halign | ⟨b,hbd,_,hbh,hbr⟩
        · apply Finset.mem_union_left
          apply Finset.mem_erase.mpr
          refine ⟨ht0,?_⟩
          apply Finset.mem_image.mpr
          refine ⟨-(g : Fin n)-(p a-a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhigh⟩,?_⟩
          rw [← hgt]; ring
        · exact False.elim (hth (hgt.symm.trans hhead))
        · have hK := hpred g hg hprev.1 hprev.2
          exact False.elim (hex (by rw [← hgt,hprev.1]; simp [E,EH,hK]))
        · have hJ : J := halign.2
          exact False.elim (hex (by rw [← hgt,halign.1]; simp [E,EA,hJ]))
        · have hg' := Finset.mem_Icc.mp hg
          have hgap : (b-p b).val=g := by
            have he : b-p b=(g : Fin n) := by linear_combination -hbr
            rw [he]; exact Nat.mod_eq_of_lt (by omega)
          have hcg := hc b hbh (by omega)
          have hgneq : (c-p c).val ≠ (b-p b).val := by
            intro he
            have he' : c-p c=b-p b := Fin.ext he
            apply htc
            rw [← hgt,← hbr]
            linear_combination he'
          have hbl : (p b-b).val < (p c-c).val := by
            rw [_root_.LX.UploadHelpers.OddWideCutCount.raw_gap_value p b (by omega),_root_.LX.UploadHelpers.OddWideCutCount.raw_gap_value p c (by omega)]
            have := (b-p b).isLt
            have := (c-p c).isLt
            omega
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨b,Finset.mem_filter.mpr ⟨hbd,hbl⟩,hbr.trans hgt⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le (Bad ∪ V) E)
    have hMW := Finset.card_union_add_card_inter M W
    have hv : V.card ≤ D.card := Finset.card_image_le
    have hBV := Finset.card_union_le Bad V
    have hd := lower_offset_drop_bound p c
    change D.card+(if p 0=p c-c then 0 else 1) ≤ height p c at hd
    have hct (he : p 0=p c-c) : T := by
      have heh : height p 0=height p c := equal_raw_offset_height p 0 c (by simpa using he)
      have heg : -p 0=c-p c := by linear_combination -he
      exact Or.inr ⟨heh.trans hcgood.1,by rw [heg]; omega,by rw [heg]; exact hcgood.2.2⟩
    have hbase : (ET ∪ {p c-c}).card ≤ (if T then 1 else 0)+(if p 0=p c-c then 0 else 1) := by
      by_cases hp0 : p 0=p c-c
      · simp [ET,hct hp0,hp0]
      · rw [ite_eq_right hp0]
        have hc := Finset.card_union_le ET {p c-c}
        rw [Finset.card_singleton,hET] at hc
        exact hc
    have hEold : E.card ≤ (if T then 1 else 0)+(if p 0=p c-c then 0 else 1)+EH.card+EA.card := by
      have h1 := Finset.card_union_le ((ET ∪ {p c-c}) ∪ EH) EA
      have h2 := Finset.card_union_le (ET ∪ {p c-c}) EH
      change E.card ≤ _ at h1
      omega
    have hE : E.card ≤ (if T then 1 else 0)+(if p 0=p c-c then 0 else 1)+EH.card+(if S then 1 else 0) := by
      by_cases hs : S
      · rw [ite_eq_left hs]
        split_ifs at hEA <;> omega
      · have hsubEA : EA ⊆ {p c-c} := by
          intro t ht
          by_cases hj : J
          · obtain ⟨b,hb⟩ := hj
            have hcb := hc b hb.1 (by have := hb.2.2.2.2.1; omega)
            have hge : (c-p c).val=(b-p b).val := by
              by_contra hne
              exact hs ⟨b,c,hb,hcgood.1,by omega,by omega⟩
            have he : p z-z=p c-c := by
              have hr := hz b hb
              have hg := Fin.ext hge
              linear_combination -hr+hg
            have ht' : t=p z-z := by simpa only [EA,ite_eq_left (show J from ⟨b,hb⟩),Finset.mem_singleton] using ht
            exact Finset.mem_singleton.mpr (ht'.trans he)
          · simp only [EA,ite_eq_right hj,Finset.notMem_empty] at ht
        have heSub : E ⊆ (ET ∪ {p c-c}) ∪ EH := by
          intro t ht
          rcases Finset.mem_union.mp ht with ht | ht
          · exact ht
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsubEA ht))
        have heCard := (Finset.card_le_card heSub).trans (Finset.card_union_le _ _)
        rw [ite_eq_right hs]
        omega
    rw [hexcess]
    omega
  · let E : Finset (Fin n) := (ET ∪ EH) ∪ EA
    have hJfalse : ¬ J := by
      rintro ⟨b,hb⟩
      have hcb := hc b hb.1 (by have := hb.2.2.2.2.1; omega)
      have hbg := hb.2.2.2.2.2
      exact hcgood ⟨hcb.1,hcb.2.1,by omega⟩
    rw [ite_eq_right hJfalse] at hEA
    have hsub : W ⊆ Bad ∪ E := by
      intro t ht
      have ht0 : t ≠ 0 := by intro he; exact hWzero (he ▸ ht)
      obtain ⟨g,hg,hgt⟩ := Finset.mem_image.mp ht
      rcases hwindow g hg with hhigh | hhead | hprev | halign | ⟨b,_,_,hbh,hbr⟩
      · apply Finset.mem_union_left
        apply Finset.mem_erase.mpr
        refine ⟨ht0,?_⟩
        apply Finset.mem_image.mpr
        refine ⟨-(g : Fin n)-(p a-a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhigh⟩,?_⟩
        rw [← hgt]; ring
      · by_cases hT : T
        · exact Finset.mem_union_right _ (by rw [← hgt,hhead]; simp [E,ET,hT])
        · apply Finset.mem_union_left
          have he : t=p 0 := hgt.symm.trans hhead
          exact he ▸ hheadBad (Finset.mem_union_right _ (he ▸ ht)) hT
      · have hK := hpred g hg hprev.1 hprev.2
        exact Finset.mem_union_right _ (by rw [← hgt,hprev.1]; simp [E,EH,hK])
      · have hJ : J := halign.2
        exact Finset.mem_union_right _ (by rw [← hgt,halign.1]; simp [E,EA,hJ])
      · have hg' := Finset.mem_Icc.mp hg
        have hgap : (b-p b).val=g := by
          have he : b-p b=(g : Fin n) := by linear_combination -hbr
          rw [he]; exact Nat.mod_eq_of_lt (by omega)
        have hcg := hc b hbh (by omega)
        exact False.elim (hcgood ⟨hcg.1,hcg.2.1,by omega⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le Bad E)
    have hE : E.card ≤ (if T then 1 else 0)+EH.card+EA.card := by
      have h1 := Finset.card_union_le (ET ∪ EH) EA
      have h2 := Finset.card_union_le ET EH
      change E.card ≤ _ at h1
      omega
    rw [hexcess]
    omega
