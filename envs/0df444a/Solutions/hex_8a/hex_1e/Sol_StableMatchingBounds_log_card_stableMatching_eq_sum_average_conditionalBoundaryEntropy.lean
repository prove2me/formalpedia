-- Prove2me | solution 1 for StableMatchingBounds.log_card_stableMatching_eq_sum_average_conditionalBoundaryEntropy
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:07:43.668791+00:00
-- url     : https://prove2.me/submissions/dc25cf44-c2d7-48f6-84bf-8478c6f86f05

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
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
import Theorems.hex_58.hex_64.Thm_StableMatchingBounds_boundaryVector_injective
import Theorems.hex_51.hex_8c.Thm_StableMatchingBounds_finiteEntropy_uniformOfFintype_map

open scoped ENNReal

namespace StableMatchingBounds

/-- 一様な入力から観測値 `b` が生じる確率は、その逆像の割合である。 -/
private theorem uniformOfFintype_map_apply_eq_ncard_div {α β : Type*}
    [Fintype α] [Nonempty α] (f : α → β) (b : β) :
    ((PMF.uniformOfFintype α).map f) b =
      (({a : α | f a = b} : Set α).ncard : ℝ≥0∞) /
        (Fintype.card α : ℝ≥0∞) := by
  classical
  have hCard : (Finset.univ.filter (fun a => b = f a)).card =
      ({a : α | f a = b} : Set α).ncard := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext a
    simp [eq_comm]
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hCard, div_eq_mul_inv]

/-- 一様分布を部分集合に条件づけると、その部分集合上の一様分布になる。 -/
private theorem uniform_filter_eq_subtype_map {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [Fintype s] [Nonempty s]
    (h : ∃ a ∈ s, a ∈ (PMF.uniformOfFintype α).support) :
    (PMF.uniformOfFintype α).filter s h = (PMF.uniformOfFintype s).map Subtype.val := by
  classical
  have hTotal : (∑' a, s.indicator (PMF.uniformOfFintype α) a) =
      (Fintype.card s : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← tsum_subtype, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply PMF.ext
  intro a
  rw [PMF.filter_apply, hTotal, uniformOfFintype_map_apply_eq_ncard_div]
  by_cases ha : a ∈ s
  · have hFiber : ({x : s | x.1 = a} : Set s) = {⟨a, ha⟩} := by
      ext x
      change x.1 = a ↔ x = (⟨a, ha⟩ : s)
      exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
    rw [Set.indicator_of_mem ha, PMF.uniformOfFintype_apply, hFiber, Set.ncard_singleton,
      Nat.cast_one, ← div_eq_mul_inv]
    have hNonzero : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hFinite : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero)
    simpa only [one_mul] using
      ENNReal.mul_div_mul_right 1 (Fintype.card s : ℝ≥0∞) hNonzero hFinite
  · have hFiber : ({x : s | x.1 = a} : Set s) = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact ha (hx ▸ x.2)
    rw [Set.indicator_of_notMem ha, zero_mul, hFiber, Set.ncard_empty, Nat.cast_zero]
    simp

/-- エントロピーは分布だけで決まり、台の有限性の証明に依存しない。 -/
private theorem finiteEntropy_congr {α : Type*} {p q : PMF α}
    (h : p = q) (hp : p.support.Finite) (hq : q.support.Finite) :
    finiteEntropy p hp = finiteEntropy q hq := by
  subst q
  rfl

open scoped Classical in
/-- 各逆像での平均を全入力について足すと、元の有限和になる。 -/
private theorem sum_fiber_average {α β : Type*} [Fintype α] (f : α → β) (g : α → ℝ) :
    (∑ a, (∑ x ∈ Finset.univ with f x = f a, g x) /
      ((Finset.univ.filter (fun x => f x = f a)).card : ℝ)) = ∑ a, g a := by
  classical
  let values := (Finset.univ : Finset α).image f
  have hMapsTo (a : α) (ha : a ∈ Finset.univ) : f a ∈ values :=
    Finset.mem_image_of_mem f ha
  calc
    _ = ∑ b ∈ values, ∑ a ∈ Finset.univ with f a = b,
        (∑ x ∈ Finset.univ with f x = b, g x) /
          ((Finset.univ.filter (fun x => f x = b)).card : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to' hMapsTo _).symm
    _ = ∑ b ∈ values, ∑ a ∈ Finset.univ with f a = b, g a := by
      apply Finset.sum_congr rfl
      intro b hb
      have hNonempty : ((Finset.univ : Finset α).filter (fun a => f a = b)).Nonempty := by
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
      have hCard := Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr hNonempty)
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hCard.ne']
    _ = _ := Finset.sum_fiberwise_of_maps_to hMapsTo g

open scoped Classical in
/-- 履歴を固定した観測値のエントロピーを、履歴と新しい観測値の逆像の濃度で表す。 -/
private theorem finiteEntropy_uniform_filter_map {α β γ : Type*}
    [Fintype α] [Nonempty α] (f : α → β) (g : α → γ) (a : α)
    (hFinite : (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g).support.Finite) :
    finiteEntropy (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g) hFinite =
      Real.log (({x : α | f x = f a} : Set α).ncard : ℝ) -
        (∑ x ∈ Finset.univ with f x = f a,
          Real.log (({y : α | f y = f x ∧ g y = g x} : Set α).ncard : ℝ)) /
          ((Finset.univ.filter (fun x => f x = f a)).card : ℝ) := by
  classical
  let s : Set α := {x | f x = f a}
  letI : Fintype s := Fintype.ofFinite s
  letI : Nonempty s := ⟨⟨a, rfl⟩⟩
  let g' (x : s) := g x.1
  have hDistribution :
      ((PMF.uniformOfFintype α).filter s ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g =
        (PMF.uniformOfFintype s).map g' := by
    rw [uniform_filter_eq_subtype_map, PMF.map_comp]
    rfl
  have hSupport : ((PMF.uniformOfFintype s).map g').support.Finite := hDistribution ▸ hFinite
  have hEntropy := (finiteEntropy_congr hDistribution hFinite hSupport).trans
    (finiteEntropy_uniformOfFintype_map g' hSupport)
  have hCard : Fintype.card s = s.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hFilterCard : ((Finset.univ : Finset α).filter (fun x => f x = f a)).card = s.ncard := by
    change (Finset.univ.filter (fun x => f x = f a)).card =
      ({x : α | f x = f a} : Set α).ncard
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp
  have hJoint (x : s) :
      ({y : s | g' y = g' x} : Set s).ncard =
        ({y : α | f y = f x.1 ∧ g y = g x.1} : Set α).ncard := by
    let equiv : ({y : s | g' y = g' x} : Set s) ≃
        ({y : α | f y = f x.1 ∧ g y = g x.1} : Set α) :=
      { toFun := fun y => ⟨y.1.1, y.1.2.trans x.2.symm, y.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1.trans x.2⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr equiv
  have hSum :
      (∑ x : s, Real.log (({y : s | g' y = g' x} : Set s).ncard : ℝ)) =
        ∑ x ∈ Finset.univ with f x = f a,
          Real.log (({y : α | f y = f x ∧ g y = g x} : Set α).ncard : ℝ) := by
    simp_rw [hJoint]
    exact (Finset.sum_subtype (p := fun x : α => x ∈ s)
      (Finset.univ.filter (fun x => f x = f a)) (by intro x; simp [s])
      (fun x => Real.log (({y : α | f y = f x ∧ g y = g x} : Set α).ncard : ℝ))).symm
  simpa only [hCard, hFilterCard, hSum] using hEntropy

/-- 連鎖律の一段を、一様な入力の逆像の対数濃度の差として表す。 -/
private theorem average_finiteEntropy_uniformOfFintype_filter_map
    {α β γ : Type*} [Fintype α] [Nonempty α] (f : α → β) (g : α → γ)
    (hFinite : ∀ a : α, (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g).support.Finite) :
    (∑ a, finiteEntropy (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g) (hFinite a)) /
        (Fintype.card α : ℝ) =
      (∑ a, Real.log (({x : α | f x = f a} : Set α).ncard : ℝ)) / (Fintype.card α : ℝ) -
        (∑ a, Real.log (({x : α | f x = f a ∧ g x = g a} : Set α).ncard : ℝ)) /
          (Fintype.card α : ℝ) := by
  classical
  simp_rw [finiteEntropy_uniform_filter_map]
  rw [Finset.sum_sub_distrib, sum_fiber_average, sub_div]

end StableMatchingBounds

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n} (U : RevealPriority smp) (hU : Function.Injective U) :
    Real.log (Fintype.card smp.StableMatching : ℝ) =
      ∑ m : smp.Man, averageOverDownsets (fun D => conditionalBoundaryEntropy D U m) := by
  classical
  letI : LinearOrder smp.Man := LinearOrder.lift' U hU
  letI : Nonempty (LowerSet (Rotation smp)) := ⟨⊥⟩
  let count := Fintype.card smp.Man
  let men : Fin count ≃o smp.Man := Fintype.orderIsoFinOfCardEq smp.Man rfl
  let prefixFiber (k : ℕ) (D : LowerSet (Rotation smp)) : Set (LowerSet (Rotation smp)) :=
    {E | ∀ v : smp.Man, (men.symm v : ℕ) < k → boundaryVector E v = boundaryVector D v}
  let avgLogSize (k : ℕ) : ℝ :=
    averageOverDownsets (fun D => Real.log ((prefixFiber k D).ncard : ℝ))

  have hEarlier (i : Fin count) (v : smp.Man) :
      U.RevealedBefore v (men i) ↔ (men.symm v : ℕ) < (i : ℕ) := by
    change v < men i ↔ men.symm v < i
    have h : men.symm v < men.symm (men i) ↔ v < men i := men.symm.lt_iff_lt
    simpa only [men.symm_apply_apply] using h.symm
  have hPrior (i : Fin count) (D : LowerSet (Rotation smp)) :
      ({E | revealHistory E U (men i) = revealHistory D U (men i)} : Set _) =
        prefixFiber (i : ℕ) D := by
    ext E
    change revealHistory E U (men i) = revealHistory D U (men i) ↔
      ∀ v : smp.Man, (men.symm v : ℕ) < (i : ℕ) → boundaryVector E v = boundaryVector D v
    constructor
    · intro h v hv
      exact congrFun h ⟨v, (hEarlier i v).mpr hv⟩
    · intro h
      funext v
      exact h v.1 ((hEarlier i v.1).mp v.2)
  have hSuccessor (i : Fin count) (D : LowerSet (Rotation smp)) :
      ({E | revealHistory E U (men i) = revealHistory D U (men i) ∧
        boundaryVector E (men i) = boundaryVector D (men i)} : Set _) =
          prefixFiber ((i : ℕ) + 1) D := by
    ext E
    have hBefore : revealHistory E U (men i) = revealHistory D U (men i) ↔
        E ∈ prefixFiber (i : ℕ) D := by
      change E ∈ ({A | revealHistory A U (men i) = revealHistory D U (men i)} : Set _) ↔ _
      rw [hPrior]
    change (revealHistory E U (men i) = revealHistory D U (men i) ∧
      boundaryVector E (men i) = boundaryVector D (men i)) ↔ E ∈ prefixFiber ((i : ℕ) + 1) D
    rw [hBefore]
    constructor
    · rintro ⟨hOld, hCurrent⟩ v hv
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
      · exact hOld v hlt
      · have hMan : v = men i := by
          have hIndex : men.symm v = i := Fin.ext heq
          simpa only [men.apply_symm_apply] using congrArg men hIndex
        simpa only [hMan] using hCurrent
    · intro h
      refine ⟨fun v hv => h v (Nat.lt_succ_of_lt hv), h (men i) ?_⟩
      simpa only [men.symm_apply_apply] using Nat.lt_succ_self (i : ℕ)

  have hStep (i : Fin count) :
      averageOverDownsets (fun D => conditionalBoundaryEntropy D U (men i)) =
        avgLogSize (i : ℕ) - avgLogSize ((i : ℕ) + 1) := by
    let f (D : LowerSet (Rotation smp)) := revealHistory D U (men i)
    let g (D : LowerSet (Rotation smp)) := boundaryVector D (men i)
    have hAverage := average_finiteEntropy_uniformOfFintype_filter_map f g (by
      intro D
      change (conditionalBoundaryDistribution D U (men i)).support.Finite
      rw [support_conditionalBoundaryDistribution]
      exact Set.finite_of_ncard_pos (candidateCount_pos D U (men i)))
    change averageOverDownsets (fun D => conditionalBoundaryEntropy D U (men i)) = _ at hAverage
    simpa only [f, g, hPrior i, hSuccessor i, avgLogSize, averageOverDownsets] using hAverage

  have hEmpty (D : LowerSet (Rotation smp)) : prefixFiber 0 D = Set.univ := by
    ext E
    simp [prefixFiber]
  have hFull (D : LowerSet (Rotation smp)) : prefixFiber count D = {D} := by
    ext E
    change (∀ v : smp.Man, (men.symm v : ℕ) < count → boundaryVector E v = boundaryVector D v) ↔ E = D
    constructor
    · intro h
      apply boundaryVector_injective
      funext v
      exact h v (men.symm v).isLt
    · rintro rfl v _
      rfl
  have hAvgZero : avgLogSize 0 = Real.log (Fintype.card (LowerSet (Rotation smp)) : ℝ) := by
    have hCardNonzero : (Fintype.card (LowerSet (Rotation smp)) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr Fintype.card_pos).ne'
    unfold avgLogSize averageOverDownsets
    simp_rw [hEmpty, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hCardNonzero]
  have hAvgFull : avgLogSize count = 0 := by
    simp [avgLogSize, averageOverDownsets, hFull]
  have hCard : Fintype.card smp.StableMatching = Fintype.card (LowerSet (Rotation smp)) :=
    Fintype.card_congr (Rotation.stableMatchingOrderIsoLowerSet (smp := smp)).toEquiv

  symm
  calc
    (∑ m : smp.Man, averageOverDownsets (fun D => conditionalBoundaryEntropy D U m)) =
        ∑ i : Fin count, averageOverDownsets (fun D => conditionalBoundaryEntropy D U (men i)) :=
      Fintype.sum_equiv men.symm.toEquiv _ _ (fun m => by simp)
    _ = ∑ i : Fin count, (avgLogSize (i : ℕ) - avgLogSize ((i : ℕ) + 1)) :=
      Finset.sum_congr rfl fun i _ => hStep i
    _ = ∑ k ∈ Finset.range count, (avgLogSize k - avgLogSize (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k => avgLogSize k - avgLogSize (k + 1)) count
    _ = -(∑ k ∈ Finset.range count, (avgLogSize (k + 1) - avgLogSize k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => (neg_sub _ _).symm
    _ = avgLogSize 0 - avgLogSize count := by rw [Finset.sum_range_sub, neg_sub]
    _ = Real.log (Fintype.card smp.StableMatching : ℝ) := by rw [hAvgZero, hAvgFull, sub_zero, hCard]
