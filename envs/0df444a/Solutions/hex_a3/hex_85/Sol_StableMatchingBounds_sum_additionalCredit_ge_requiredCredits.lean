-- Prove2me | solution 1 for StableMatchingBounds.sum_additionalCredit_ge_requiredCredits
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:41:15.948279+00:00
-- url     : https://prove2.me/submissions/4e4739f7-d882-4c23-9248-85e9b823f245

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.Minimal
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_d7.hex_c9.Def_StableMatchingBounds_LocalCharging_Assignment
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
import Definitions.hex_7a.hex_da.Def_StableMatchingBounds_LocalCharging_Recipients
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_13.hex_6b.Thm_StableMatchingBounds_ChargeAssignment_load_le_ten_mul_creditUnit

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- クラス B と C は互いに素である。 -/
private theorem disjoint_classB_classC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Disjoint (classB D dir) (classC D dir) := by
  apply Set.disjoint_left.mpr
  intro m hB hC
  have h : 4 ≤ Cone.kthSupportSize D dir m 2 := hB.2
  rw [hC.2] at h
  norm_num at h

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

open FourPerson

/-- Strong でない男性には依頼が割り当てられない。 -/
private theorem ChargeAssignment.load_eq_zero_of_not_strong
    (A : ChargeAssignment D dir) (h : smp.Man) (hh : ¬ IsStrong D dir h) :
    A.load h = 0 := by
  have hs : {m : SimpleRequester D dir | (A.simpleRecipient m).val = h} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro m hm
    exact hh (hm ▸ (A.simpleRecipient m).property)
  have hi : {a : ImageRequester D dir | (A.imageRecipient a).val = h} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hh (ha ▸ (A.imageRecipient a).property)
  simp [ChargeAssignment.load, ChargeAssignment.simpleRequestCount,
    ChargeAssignment.imageRequestCount, hs, hi]

end StableMatchingBounds

open StableMatching StableMatching.SMP

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

/-- 有限型の全要素を所属条件で絞って、集合の有限集合表示を得る。 -/
private theorem toFinset_eq_filter_univ {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] :
    (Set.toFinite S).toFinset = Finset.univ.filter (· ∈ S) := by
  classical
  ext x
  rw [Set.Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun hx => ⟨Finset.mem_univ _, hx⟩, And.right⟩

/-- 有限写像の各ファイバーの濃度を足すと、定義域の濃度になる。 -/
private theorem sum_ncard_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    (∑ b : β, ({a : α | f a = b} : Set α).ncard) = Nat.card α := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  calc
    _ = ∑ b : β, ∑ a ∈ Finset.univ with f a = b, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
        toFinset_eq_filter_univ {a : α | f a = b}]
      simp
    _ = ∑ _ : α, (1 : ℕ) := Finset.sum_fiberwise Finset.univ f (fun _ => 1)
    _ = Nat.card α := by simp [Nat.card_eq_fintype_card]

/-- 各依頼は一人に割り当てられるため、全員の負荷の和は依頼額の和になる。 -/
private theorem ChargeAssignment.sum_load (A : ChargeAssignment D dir) :
    (∑ h : smp.Man, A.load h) =
      creditUnit * (Nat.card (SimpleRequester D dir) : ℝ) +
        4 * creditUnit * (Nat.card (ImageRequester D dir) : ℝ) := by
  have hs : (∑ h : smp.Man, (A.simpleRequestCount h : ℝ)) =
      (Nat.card (SimpleRequester D dir) : ℝ) := by
    unfold ChargeAssignment.simpleRequestCount
    exact_mod_cast sum_ncard_fibers (fun m => (A.simpleRecipient m).val)
  have hi : (∑ h : smp.Man, (A.imageRequestCount h : ℝ)) =
      (Nat.card (ImageRequester D dir) : ℝ) := by
    unfold ChargeAssignment.imageRequestCount
    exact_mod_cast sum_ncard_fibers (fun a => (A.imageRecipient a).val)
  simp only [ChargeAssignment.load, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hi]

/-- 集合上でのみ定数を足すと、その集合の濃度と定数の積になる。 -/
private theorem sum_ite_mem_ncard {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] (c : ℝ) :
    (∑ x : α, if x ∈ S then c else 0) = (S.ncard : ℝ) * c := by
  rw [← Finset.sum_filter, ← toFinset_eq_filter_univ S, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card S (Set.toFinite S)]

/-- 自分で賄う額と割り当てられた依頼額は、その男性の追加クレジットで賄える。 -/
private theorem allocatedCredit_le_additionalCredit (A : ChargeAssignment D dir) (m : smp.Man) :
    (by
      classical
      exact A.load m + (if IsSelfSufficientSimple D dir m then creditUnit else 0) +
        (if IsSelfSufficientImage D dir m then 4 * creditUnit else 0)) ≤
      additionalCredit D dir m := by
  classical
  by_cases hh : IsStrong D dir m
  · have hs : ¬ IsSelfSufficientSimple D dir m := by
      intro h
      have hSize := hh.1
      have hTwo : Cone.kthSupportSize D dir m 1 = 2 := h.1
      rw [hTwo] at hSize
      norm_num at hSize
    have hi : ¬ IsSelfSufficientImage D dir m := by
      intro h
      obtain ⟨a, ha⟩ := h.1
      have hSize := hh.1
      rw [← ha, (kthSupportSize_imageOfC D dir a).1] at hSize
      norm_num at hSize
    simpa [additionalCredit, hh, hs, hi] using A.load_le_ten_mul_creditUnit m hh
  · have hZero := A.load_eq_zero_of_not_strong m hh
    by_cases hs : IsSelfSufficientSimple D dir m
    · have hi : ¬ IsSelfSufficientImage D dir m :=
        fun hi => Set.disjoint_left.mp (disjoint_classI_simple D dir) hi.1 hs.1
      simp [additionalCredit, hZero, hs, hi]
    · by_cases hi : IsSelfSufficientImage D dir m <;> simp [additionalCredit, hZero, hh, hs, hi]

end StableMatchingBounds

open StableMatching StableMatching.SMP

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}


theorem solution
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    creditUnit * ((classB D dir).ncard + (classC D dir).ncard : ℝ) +
      4 * creditUnit * ((classI D dir).ncard : ℝ) ≤
      ∑ m : smp.Man, additionalCredit D dir m := by
  classical
  let A := chooseChargeAssignment D dir
  let S : Set smp.Man := {m | IsSimple D dir m}
  let Sₛ : Set smp.Man := {m | IsSelfSufficientSimple D dir m}
  let Iₛ : Set smp.Man := {a | IsSelfSufficientImage D dir a}
  have hsSplit :
      Nat.card (SimpleRequester D dir) + Sₛ.ncard = (classB D dir).ncard + (classC D dir).ncard := by
    have hUnion : S = classB D dir ∪ classC D dir :=
      Set.ext fun m => isSimple_iff_mem_classB_or_classC D dir m
    change Nat.card (↥(S \ Sₛ)) + Sₛ.ncard = _
    rw [Nat.card_coe_set_eq, Set.ncard_diff_add_ncard_of_subset (show Sₛ ⊆ S from fun _ h => h.1),
      hUnion, Set.ncard_union_eq (disjoint_classB_classC D dir)]
  have hiSplit : Nat.card (ImageRequester D dir) + Iₛ.ncard = (classI D dir).ncard := by
    let e : ImageRequester D dir ≃ ↥(classI D dir \ Iₛ) :=
      { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
        invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_coe_set_eq,
      Set.ncard_diff_add_ncard_of_subset (show Iₛ ⊆ classI D dir from fun _ h => h.1)]
  have hTotal :
      (∑ m : smp.Man, (A.load m + (if m ∈ Sₛ then creditUnit else 0) +
        (if m ∈ Iₛ then 4 * creditUnit else 0))) ≤ ∑ m : smp.Man, additionalCredit D dir m :=
    Finset.sum_le_sum fun m _ => allocatedCredit_le_additionalCredit A m
  simp only [Finset.sum_add_distrib] at hTotal
  rw [A.sum_load, sum_ite_mem_ncard Sₛ creditUnit, sum_ite_mem_ncard Iₛ (4 * creditUnit)] at hTotal
  have hsSplitReal :
      (Nat.card (SimpleRequester D dir) : ℝ) + (Sₛ.ncard : ℝ) =
        ((classB D dir).ncard + (classC D dir).ncard : ℝ) := by exact_mod_cast hsSplit
  have hiSplitReal :
      (Nat.card (ImageRequester D dir) : ℝ) + (Iₛ.ncard : ℝ) =
        ((classI D dir).ncard : ℝ) := by exact_mod_cast hiSplit
  calc
    _ = creditUnit * ((Nat.card (SimpleRequester D dir) : ℝ) + (Sₛ.ncard : ℝ)) +
          4 * creditUnit * ((Nat.card (ImageRequester D dir) : ℝ) + (Iₛ.ncard : ℝ)) := by
      rw [hsSplitReal, hiSplitReal]
    _ = creditUnit * (Nat.card (SimpleRequester D dir) : ℝ) +
          4 * creditUnit * (Nat.card (ImageRequester D dir) : ℝ) +
          (Sₛ.ncard : ℝ) * creditUnit + (Iₛ.ncard : ℝ) * (4 * creditUnit) := by ring
    _ ≤ _ := hTotal
