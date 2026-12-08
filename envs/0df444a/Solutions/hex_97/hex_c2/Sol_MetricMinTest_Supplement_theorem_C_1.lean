-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_C_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T21:43:48.890463+00:00
-- url     : https://prove2.me/submissions/ec3a6dad-cc11-451e-979b-038d2aae3b53

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
import Definitions.hex_b4.hex_be.Def_MetricMinTest_Supplement_twoPhase
import Theorems.hex_3f.hex_d9.Thm_MetricMinTest_lemma_A_1
import Theorems.hex_04.hex_eb.Thm_MetricMinTest_lemma_B_1
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Order.Monotone.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/- ExactStopProof -/
section
namespace MetricMinTest.Supplement

abbrev Test (ι : Type) := ι × ℝ × ℝ × ℝ × ℕ
def testBudget {ι : Type} (tests : List (Test ι)) : ℕ :=
  (tests.map (fun q => q.2.2.2.2)).sum

theorem seqStatus_terminal_of_budget {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (hlen : testBudget tests ≤ xs.length) :
    ∃ b, seqStatus tests xs = Sum.inr b := by
  induction tests generalizing xs with
  | nil => exact ⟨true, rfl⟩
  | cons q qs ih =>
    rcases q with ⟨j,a,eta,beta,N⟩
    change N + testBudget qs ≤ xs.length at hlen
    rw [seqStatus]
    split
    · rename_i n hn
      have hm := List.mem_of_find?_eq_some hn
      have hnN : n ≤ N := by
        have h := List.mem_range'_1.mp hm
        omega
      exact ih (xs.drop n) (by simp only [List.length_drop]; omega)
    · rw [if_pos (by omega : N ≤ xs.length)]
      exact ⟨false,rfl⟩

/-- If no history up to time n has stopped, a query is appended at every step. -/
theorem hist_length_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (n : ℕ) :
    (T.hist ξ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tester.hist]
    split
    · rename_i h
      exact (alive n h).elim
    · simp [ih]

theorem hist_take_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (k b : ℕ) :
    (T.hist ξ ω (k+b)).take k = T.hist ξ ω k := by
  induction b with
  | zero => simp [hist_length_if_no_stop T ξ ω alive k]
  | succ b ih =>
    rw [Nat.add_succ, Tester.hist]
    split
    · exact ih
    · rw [List.take_append_of_le_length (by rw [hist_length_if_no_stop T ξ ω alive]; omega)]
      exact ih

/-- Any exact tester with a fixed screening prefix and then a finite sequence of
bounded one-stream clean-up tests stops on every table, regardless of observation law. -/
theorem screening_then_cleanup_stops {ι : Type} [DecidableEq ι] (T : Tester ι)
    (T1 : ℕ) (tests : List (ι × ℝ) → List (Test ι))
    (rule : ∀ ξ h, T1 ≤ h.length →
      T.next ξ h =
        (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    (ξ : T.Ξ) (ω : ι → ℕ → ℝ) :
    T.stopTime ξ ω ≠ ⊤ := by
  intro ht
  have alive (n : ℕ) : T.next ξ (T.hist ξ ω n) ≠ none := by
    intro hn
    have hh : T.stopTime ξ ω ≤ (n : ℕ∞) :=
      iInf_le_of_le n (iInf_le_of_le hn le_rfl)
    rw [ht] at hh
    exact (ENat.natCast_lt_top n).not_ge hh
  let B := testBudget (tests (T.hist ξ ω T1))
  let h := T.hist ξ ω (T1+B)
  have hlen : h.length = T1+B := hist_length_if_no_stop T ξ ω alive _
  have hp : h.take T1 = T.hist ξ ω T1 := hist_take_if_no_stop T ξ ω alive T1 B
  have hB : testBudget (tests (h.take T1)) ≤ ((h.drop T1).map Prod.snd).length := by
    rw [hp, List.length_map, List.length_drop, hlen]
    change B ≤ T1 + B - T1
    omega
  obtain ⟨b,hb⟩ := seqStatus_terminal_of_budget _ _ hB
  have hn := rule ξ h (by omega)
  rw [hb] at hn
  exact alive (T1+B) hn

end MetricMinTest.Supplement
end

/- ExactStopTwoPhase -/
section
namespace MetricMinTest.Supplement
/-- The deterministic stopping clause of the site's exact Theorem C.1. No probabilistic
assumptions are needed for finite stopping. Correctness and expected cost are separate. -/
theorem twoPhase_stops_on_every_input {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (ξ : (twoPhase d γ δ Z r w ord).Ξ) (ω : ι → ℕ → ℝ) :
    (twoPhase d γ δ Z r w ord).stopTime ξ ω ≠ ⊤ := by
  classical
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (Test ι) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  refine screening_then_cleanup_stops (twoPhase d γ δ Z r w ord) T1 tests ?_ ξ ω
  intro seed h hlen
  unfold twoPhase
  dsimp only
  rw [if_neg (Nat.not_lt.mpr hlen)]

end MetricMinTest.Supplement
end

/- ExactStopTrace -/
section
namespace MetricMinTest.Supplement

/-- An accepting clean-up consists of disjoint consecutive positive-length chunks,
with each statistic crossing its own threshold by its cap. -/
def PassedChunks {ι : Type} : List (Test ι) → List ℝ → Prop
  | [], _ => True
  | (_, a, eta, beta, cap) :: rest, xs =>
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ cap ∧ n ≤ xs.length ∧
      beta ≤ oneStreamStat eta a (fun t => xs.getD t 0) n ∧ PassedChunks rest (xs.drop n)

theorem seqStatus_accept_has_chunks {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) : PassedChunks tests xs := by
  induction tests generalizing xs with
  | nil => trivial
  | cons q qs ih =>
    rcases q with ⟨j,a,eta,beta,N⟩
    rw [seqStatus] at h
    split at h
    · rename_i n hn
      have hm := List.mem_range'_1.mp (List.mem_of_find?_eq_some hn)
      have hp := List.find?_some hn
      have hp' : n ≤ xs.length ∧
          beta ≤ oneStreamStat eta a (fun t => xs.getD t 0) n := of_decide_eq_true hp
      exact ⟨n, hm.1, by omega, hp'.1, hp'.2, ih _ h⟩
    · split at h <;> cases h

end MetricMinTest.Supplement
end

/- ExactStopOffsets -/
section
namespace MetricMinTest.Supplement

/-- Each named test in an accepting trace has a crossing at an actual offset of
the original clean-up history, within the available data and the test's cap. -/
theorem passedChunks_has_offset {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : PassedChunks tests xs) (q : Test ι) (hq : q ∈ tests) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k + n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n := by
  induction tests generalizing xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases p with ⟨j,a,eta,beta,N⟩
    obtain ⟨n, hn, hnN, hlen, hpass, hrest⟩ := h
    rcases List.mem_cons.mp hq with he | hm
    · subst q
      exact ⟨0,n,hn,hnN,by omega,by simpa using hpass⟩
    · obtain ⟨k,t,ht,htcap,htlen,htpass⟩ := ih (xs.drop n) hrest hm
      refine ⟨n+k,t,ht,htcap,?_,?_⟩
      · simp only [List.length_drop] at htlen
        omega
      · simpa only [List.drop_drop, Nat.add_comm] using htpass

theorem seqStatus_accept_has_offset {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) (q : Test ι) (hq : q ∈ tests) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k + n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n :=
  passedChunks_has_offset tests xs (seqStatus_accept_has_chunks tests xs h) q hq

end MetricMinTest.Supplement
end

/- ExactAcceptBridge -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- An accepted run must provide crossing evidence for each target: either the
screening statistic crossed by its horizon or that target's bounded cleanup did. -/
theorem twoPhase_accept_forces_each_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (h : List (ι × ℝ)) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ h = true) :
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
  (∃ q ∈ tests (h.take T1), q.1 = z ∧ ∃ k n : ℕ,
    1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ ((h.drop T1).map Prod.snd).length ∧
    q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n) := by
  intro L' T1 stat survivors tests
  by_cases hh : ∃ t ≤ T1, L' ≤ stat z (h.take T1) t
  · exact Or.inl hh
  · right
    have hzsurvive : z ∈ survivors (h.take T1) := by
      change z ∈ ord.filter _
      rw [List.mem_filter]
      refine ⟨hord, decide_eq_true ?_⟩
      exact ⟨hz, fun t ht => lt_of_not_ge (fun hx => hh ⟨t,ht,hx⟩)⟩
    let q : Test ι := (z, r, γ - r, L',
      ⌈32 * ((γ - r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊)
    have hq : q ∈ tests (h.take T1) := List.mem_map.mpr ⟨z,hzsurvive,rfl⟩
    change (if h.length < T1 then false else
      (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
      = true at hacc
    split at hacc
    · contradiction
    · have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr true := by
        cases hh : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
        | inl j => simp only [hh, Sum.elim_inl, Bool.false_eq_true] at hacc
        | inr b => exact congrArg Sum.inr (by simpa only [hh, Sum.elim_inr, id_eq] using hacc)
      exact ⟨q,hq,rfl,seqStatus_accept_has_offset _ _ hrun q hq⟩

end MetricMinTest.Supplement
end

/- ExactAcceptanceProbability -/
section
open MeasureTheory
open Function
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- An adaptive start does not multiply the unconditional error bound by the
number of possible offsets. Gate disjointness and independence at each fixed
offset are the exact hypotheses required. -/
theorem random_offset_crossing_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (gate cross : ℕ → Set Ω) (e : ℝ≥0∞)
    (hgate : ∀ k, MeasurableSet (gate k))
    (hdisj : Pairwise (Disjoint on gate))
    (hindep : ∀ k, μ (gate k ∩ cross k) = μ (gate k) * μ (cross k))
    (hcross : ∀ k, μ (cross k) ≤ e) :
    μ (⋃ k, gate k ∩ cross k) ≤ μ (⋃ k, gate k) * e := by
  calc
    _ ≤ ∑' k, μ (gate k ∩ cross k) := measure_iUnion_le _
    _ ≤ ∑' k, μ (gate k) * e := ENNReal.tsum_le_tsum (fun k => by
      rw [hindep k]
      exact mul_le_mul' le_rfl (hcross k))
    _ = _ := by rw [ENNReal.tsum_mul_right, measure_iUnion hdisj hgate]

/-- The probability bookkeeping for the two-stage false-acceptance argument.
It takes the one-coordinate screening bound and the fixed-offset clean-up bounds
as inputs, while handling the adaptive choice of the offset without a union penalty. -/
theorem two_stage_false_acceptance_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : μ Set.univ ≤ 1) (A S : Set Ω)
    (gate cross : ℕ → Set Ω) (e₁ e₂ : ℝ≥0∞)
    (he : A ⊆ S ∪ (⋃ k, gate k ∩ cross k)) (hs : μ S ≤ e₁)
    (hgate : ∀ k, MeasurableSet (gate k))
    (hdisj : Pairwise (Disjoint on gate))
    (hindep : ∀ k, μ (gate k ∩ cross k) = μ (gate k) * μ (cross k))
    (hcross : ∀ k, μ (cross k) ≤ e₂) :
    μ A ≤ e₁ + e₂ := by
  calc
    _ ≤ μ (S ∪ (⋃ k, gate k ∩ cross k)) := measure_mono he
    _ ≤ μ S + μ (⋃ k, gate k ∩ cross k) := measure_union_le _ _
    _ ≤ e₁ + e₂ := by
      apply add_le_add hs
      refine (random_offset_crossing_bound μ gate cross e₂ hgate hdisj hindep hcross).trans ?_
      calc
        _ ≤ 1 * e₂ := mul_le_mul' ((measure_mono (Set.subset_univ _)).trans hμ) le_rfl
        _ = e₂ := by simp

end MetricMinTest.Supplement
end

/- ExactBlockIndependence -/
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

/-- Two measurable events computed from disjoint coordinate sets of a family of
independent coordinates have exactly the product probability. The sets need not
be finite, which accommodates an entire, not-yet-consumed stream suffix. -/
theorem coordinate_blocks_event_product {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : I → Type} [∀ i, MeasurableSpace (Y i)] (X : ∀ i, Ω → Y i)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S R : Set I) (hd : Disjoint S R)
    (A : Set (∀ i : S, Y i.1)) (B : Set (∀ i : R, Y i.1)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let E := (fun o (i : S) => X i.1 o) ⁻¹' A
    let F := (fun o (i : R) => X i.1 o) ⁻¹' B
    μ (E ∩ F) = μ E * μ F := by
  let m (i : I) := MeasurableSpace.comap (X i) inferInstance
  have hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) :=
    fun i => measurable_iff_comap_le.mp (hX i)
  have hind := indep_iSup_of_disjoint hm hi hd
  have hcoord (U : Set I) :
      @Measurable Ω (∀ i : U, Y i.1) (⨆ i ∈ U, m i) inferInstance (fun o i => X i.1 o) := by
    let : MeasurableSpace Ω := ⨆ i ∈ U, m i
    exact measurable_pi_lambda _ (fun i => measurable_iff_comap_le.mpr
      (le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)))
  exact (hind.indepSet_of_measurableSet ((hcoord S) hA) ((hcoord R) hB)).measure_inter_eq_mul

end MetricMinTest.Supplement
end

/- ExactAcceptanceCombined -/
section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- Assembly for the exact test's null argument once its gate and crossing
events are measurable functions of the appropriate coordinate blocks. -/
theorem two_stage_bound_from_coordinate_blocks {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : μ Set.univ ≤ 1) {Y : I → Type} [∀ i, MeasurableSpace (Y i)]
    (X : ∀ i, Ω → Y i) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (past fresh : ℕ → Set I) (hd : ∀ k, Disjoint (past k) (fresh k))
    (gate : ∀ k : ℕ, Set (∀ i : past k, Y i.1))
    (cross : ∀ k : ℕ, Set (∀ i : fresh k, Y i.1))
    (hmG : ∀ k, MeasurableSet (gate k)) (hmC : ∀ k, MeasurableSet (cross k))
    (G C : ℕ → Set Ω)
    (hG : ∀ k, G k = (fun o (i : past k) => X i.1 o) ⁻¹' gate k)
    (hC : ∀ k, C k = (fun o (i : fresh k) => X i.1 o) ⁻¹' cross k)
    (hGd : Pairwise (Disjoint on G))
    (A S : Set Ω) (e₁ e₂ : ℝ≥0∞)
    (he : A ⊆ S ∪ (⋃ k, G k ∩ C k)) (hs : μ S ≤ e₁)
    (hc : ∀ k, μ (C k) ≤ e₂) :
    μ A ≤ e₁ + e₂ := by
  apply two_stage_false_acceptance_bound μ hμ A S G C _ _ he hs _ hGd _ hc
  · intro k
    rw [hG k]
    exact (measurable_pi_lambda _ (fun i => hX i.1)) (hmG k)
  · intro k
    rw [hG k, hC k]
    exact coordinate_blocks_event_product μ X hX hi (past k) (fresh k) (hd k)
      (gate k) (cross k) (hmG k) (hmC k)

end MetricMinTest.Supplement
end

/- ExactPrefixCrossing -/
section
open scoped BigOperators

namespace MetricMinTest.Supplement

theorem oneStreamStat_take {η a : ℝ} (xs : List ℝ) (k n : ℕ) (hn : n ≤ k) :
    oneStreamStat η a (fun t => (xs.take k).getD t 0) n =
      oneStreamStat η a (fun t => xs.getD t 0) n := by
  unfold oneStreamStat
  congr 2
  apply Finset.sum_congr rfl
  intro t ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ((Finset.mem_range.mp ht).trans_le hn)]

open Classical in
noncomputable def firstCrossing (a η β : ℝ) (N : ℕ) (xs : List ℝ) : Option ℕ :=
  (List.range' 1 N).find? (fun n =>
    decide (n ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) n))

/-- The selected crossing is causal: at an earlier observed prefix it is absent;
once the prefix contains that crossing, the same first crossing is returned. -/
theorem firstCrossing_take (a η β : ℝ) (N : ℕ) (xs : List ℝ) (n k : ℕ)
    (h : firstCrossing a η β N xs = some n) :
    firstCrossing a η β N (xs.take k) = if n ≤ k then some n else none := by
  classical
  unfold firstCrossing at h ⊢
  let p := fun t => decide (t ≤ xs.length ∧ β ≤ oneStreamStat η a (fun l => xs.getD l 0) t)
  let q := fun t => decide (t ≤ (xs.take k).length ∧
    β ≤ oneStreamStat η a (fun l => (xs.take k).getD l 0) t)
  have he (t : ℕ) : q t = true ↔ p t = true ∧ t ≤ k := by
    change decide _ = true ↔ decide _ = true ∧ t ≤ k
    simp only [decide_eq_true_eq, List.length_take, le_min_iff]
    by_cases ht : t ≤ k
    · rw [oneStreamStat_take xs k t ht]
      simp [ht]
    · simp [ht]
  change (List.range' 1 N).find? p = some n at h
  change (List.range' 1 N).find? q = _
  obtain ⟨hp, pre, post, hsplit, hnpre⟩ := List.find?_eq_some_iff_append.1 h
  by_cases hk : n ≤ k
  · rw [if_pos hk]
    apply List.find?_eq_some_iff_append.2
    refine ⟨(he n).2 ⟨hp,hk⟩,pre,post,hsplit,?_⟩
    intro t ht
    have hh := hnpre t ht
    cases hpq : q t
    · rfl
    · have hpt := ((he t).1 hpq).1
      simp [hpt] at hh
  · rw [if_neg hk]
    apply List.find?_eq_none.2
    intro t ht hqt
    have htq := (he t).1 hqt
    rw [hsplit, List.mem_append, List.mem_cons] at ht
    rcases ht with hpre | heq | hpost
    · simpa [htq.1] using hnpre t hpre
    · exact hk (heq ▸ htq.2)
    · have hs : (List.range' 1 N).Pairwise (· < ·) := List.pairwise_lt_range' 1
      rw [hsplit, List.pairwise_append, List.pairwise_cons] at hs
      exact hk ((hs.2.1.1 t hpost).le.trans htq.2)

end MetricMinTest.Supplement
end

/- ExactActiveInterval -/
section
namespace MetricMinTest.Supplement

theorem seqStatus_cons_crossing {ι : Type} (j : ι) (a η β : ℝ) (N : ℕ)
    (qs : List (Test ι)) (xs : List ℝ) (n : ℕ)
    (h : firstCrossing a η β N xs = some n) :
    seqStatus ((j,a,η,β,N) :: qs) xs = seqStatus qs (xs.drop n) := by
  classical
  change (match firstCrossing a η β N xs with
    | some m => seqStatus qs (xs.drop m)
    | none => if N ≤ xs.length then Sum.inr false else Sum.inl j)
    = seqStatus qs (xs.drop n)
  rw [h]

theorem seqStatus_cons_pending {ι : Type} (j : ι) (a η β : ℝ) (N : ℕ)
    (qs : List (Test ι)) (xs : List ℝ)
    (h : firstCrossing a η β N xs = none) (hlen : xs.length < N) :
    seqStatus ((j,a,η,β,N) :: qs) xs = Sum.inl j := by
  classical
  change (match firstCrossing a η β N xs with
    | some m => seqStatus qs (xs.drop m)
    | none => if N ≤ xs.length then Sum.inr false else Sum.inl j)
    = Sum.inl j
  rw [h]
  exact if_neg (Nat.not_le.mpr hlen)

/-- The selected crossing chunk belongs to the target not just by position but by
the deterministic query rule: at every prefix within the chunk it requests that
target, and the final statistic crosses its boundary. -/
theorem seqStatus_accept_has_active_interval {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) (q : Test ι) (hq : q ∈ tests) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n ∧
      ∀ t, t < n → seqStatus tests (xs.take (k+t)) = Sum.inl q.1 := by
  classical
  induction tests generalizing xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases p with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus ps (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      split at h <;> cases h
    | some m =>
      have hres := List.find?_some hf
      have hb : m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m :=
        of_decide_eq_true hres
      have hm := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
      have hmN : m ≤ N := by omega
      rcases List.mem_cons.mp hq with he | hmem
      · subst q
        refine ⟨0,m,hm.1,hmN,by omega,by simpa using hb.2,?_⟩
        intro t ht
        rw [Nat.zero_add]
        have hnone := firstCrossing_take a η β N xs m t hf
        rw [if_neg (Nat.not_le.mpr ht)] at hnone
        exact seqStatus_cons_pending j a η β N ps _ hnone (by simp; omega)
      · rw [seqStatus_cons_crossing j a η β N ps xs m hf] at h
        obtain ⟨k,n,hn,hN,hkn,hex,hqs⟩ := ih (xs.drop m) h hmem
        refine ⟨m+k,n,hn,hN,?_,?_,?_⟩
        · simp only [List.length_drop] at hkn
          omega
        · simpa only [List.drop_drop, Nat.add_comm] using hex
        · intro t ht
          have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
          rw [if_pos (by omega)] at hsome
          rw [seqStatus_cons_crossing j a η β N ps _ m hsome, List.drop_take]
          have he : m + k + t - m = k+t := by omega
          rw [he]
          exact hqs t ht

end MetricMinTest.Supplement
end

/- ExactIIDTail -/
section
open MeasureTheory MeasurableEquiv

namespace MetricMinTest.Supplement

/-- Deleting any deterministic number of coordinates from an iid stream leaves
its law unchanged. Combined with the separate gate lemma this avoids treating an
arbitrary data-dependent shift as independent. -/
theorem iid_tail_map {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun xs (t : ℕ) => xs (m+t)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  let f : ℕ → ℕ := fun t => m+t
  have hf : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    omega
  let S := Set.range f
  let e : ℕ ≃ S := Equiv.ofInjective f hf
  let g : (S → E) → (ℕ → E) := piCongrLeft (fun _ : ℕ => E) e.symm
  have hfun : (fun (xs : ℕ → E) (t : ℕ) => xs (m+t)) = g ∘ (S.domRestrict : (ℕ → E) → (S → E)) := by
    funext xs t
    change xs (m+t) = piCongrLeft (fun _ : ℕ => E) e.symm (S.domRestrict xs) t
    have hh := piCongrLeft_apply_apply (β := fun _ : ℕ => E) e.symm (S.domRestrict xs) (e t)
    rw [e.symm_apply_apply] at hh
    exact hh.symm
  rw [hfun, ← Measure.map_map (piCongrLeft (fun _ : ℕ => E) e.symm).measurable (by fun_prop),
    Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ν) e.symm

/-- Hitting a fixed statistical boundary at some finite observation count is a
measurable event of that stream. -/
theorem stream_crossing_measurable (η a β : ℝ) :
    MeasurableSet {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  classical
  have he : {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} =
      ⋃ n : ℕ, {xs : ℕ → ℝ | 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by ext; simp
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : 1 ≤ n
  · have hm : Measurable (fun xs => oneStreamStat η a xs n) := by
      unfold oneStreamStat
      fun_prop
    simpa only [hn, true_and] using measurableSet_le measurable_const hm
  · simp [hn]

/-- The probability of crossing the bound at a fixed offset is exactly the same
as at offset zero, including the event of ever crossing. -/
theorem iid_tail_crossing_measure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) (η a β : ℝ) :
    Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a (fun t => xs (m+t)) n} =
      Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  let f : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
  let A : Set (ℕ → ℝ) := {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  change Measure.infinitePi (fun _ : ℕ => ν) (f ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_pi_lambda _ (fun t => measurable_pi_apply (m+t)))
    (stream_crossing_measurable η a β), iid_tail_map]

end MetricMinTest.Supplement
end

/- ExactFreshStream -/
section
namespace MetricMinTest

/-- At each recorded query, the returned observation uses precisely the next
coordinate of the stream with that query's label. Stopped runs may be padded in
the recursion but do not append any further observations. -/
theorem hist_coordinate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    let j := h[k].1
    h[k].2 = ω j ((h.take k).countP (fun p => decide (p.1 = j))) := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simp
        rfl

end MetricMinTest
end

/- ExactStreamMask -/
section
namespace MetricMinTest

/-- Changing a stream at or after coordinate m cannot change a history that has
consumed only its first m entries. This identifies the consumed prefix on which an
adaptive selection is allowed to depend. -/
theorem hist_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.hist ξ ω n = T.hist ξ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      have hpre : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m := by
        simpa only [Tester.hist, hq] using hbudget
      have hh := ih hpre
      simp only [Tester.hist, ← hh, hq]
    | some i =>
      have hcount :
          (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) + (if i = j then 1 else 0) ≤ m := by
        simpa only [Tester.hist, hq, List.countP_append, List.countP_cons, List.countP_nil,
          zero_add, decide_eq_true_eq] using hbudget
      have hh := ih (by omega)
      have hi : i ≠ j ∨ (T.hist ξ ω n).countP (fun p => decide (p.1 = i)) < m := by
        by_cases hij : i = j
        · subst i
          right
          simpa using hcount
        · exact Or.inl hij
      simp only [Tester.hist, ← hh, hq, agree i _ hi]

/-- At the instant before querying a stream's coordinate m, both the history and
the action are fixed without looking at coordinate m or later in that stream. -/
theorem next_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.next ξ (T.hist ξ ω n) = T.next ξ (T.hist ξ ω' n) :=
  congrArg (T.next ξ) (hist_eq_of_masked_stream T ξ ω ω' j m n agree hbudget)

end MetricMinTest
end

/- ExactCleanupGate -/
section
namespace MetricMinTest

/-- Raw count of observations consumed from a named stream. -/
def streamCount {ι : Type} [DecidableEq ι] (j : ι) (h : List (ι × ℝ)) : ℕ :=
  h.countP (fun p => decide (p.1 = j))

theorem hist_streamCount_mono {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) :
    Monotone (fun n => streamCount j (T.hist ξ ω n)) := by
  apply monotone_nat_of_le_succ
  intro n
  cases hq : T.next ξ (T.hist ξ ω n) with
  | none => simp [Tester.hist, hq]
  | some i => simp [Tester.hist, hq, streamCount, List.countP_cons]

/-- First query of j after the screening phase starts cleanup of j. The gate
records how much of stream j was already consumed before making that query. -/
def cleanupGate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) : Prop :=
  ∃ n, start ≤ n ∧ T.next ξ (T.hist ξ ω n) = some j ∧
    streamCount j (T.hist ξ ω n) = m ∧
    ∀ k, start ≤ k → k < n → T.next ξ (T.hist ξ ω k) ≠ some j

theorem cleanupGate_offset_unique {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m m' : ℕ)
    (h : cleanupGate T ξ ω j start m) (h' : cleanupGate T ξ ω j start m') :
    m = m' := by
  obtain ⟨n,hs,hq,hc,hfirst⟩ := h
  obtain ⟨n',hs',hq',hc',hfirst'⟩ := h'
  have hn : n = n' := by
    rcases lt_trichotomy n n' with hlt | he | hgt
    · exact (hfirst' _ hs hlt hq).elim
    · exact he
    · exact (hfirst _ hs' hgt hq').elim
  subst n'
  exact hc.symm.trans hc'

theorem cleanupGate_congr_mask {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (start m : ℕ)
    (hagree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c) :
    cleanupGate T ξ ω j start m ↔ cleanupGate T ξ ω' j start m := by
  have move (v v' : ι → ℕ → ℝ)
      (ha : ∀ i c, i ≠ j ∨ c < m → v i c = v' i c)
      (h : cleanupGate T ξ v j start m) : cleanupGate T ξ v' j start m := by
    obtain ⟨n,hs,hq,hc,hfirst⟩ := h
    have hh (k : ℕ) (hk : k ≤ n) : T.hist ξ v k = T.hist ξ v' k := by
      apply hist_eq_of_masked_stream T ξ v v' j m k ha
      change streamCount j (T.hist ξ v k) ≤ m
      rw [← hc]
      exact hist_streamCount_mono T ξ v j hk
    refine ⟨n,hs,?_,?_,?_⟩
    · rwa [← hh n le_rfl]
    · rwa [← hh n le_rfl]
    · intro k hsk hk
      rw [← hh k hk.le]
      exact hfirst k hsk hk
  exact ⟨move ω ω' hagree, move ω' ω (fun i c hc => (hagree i c hc).symm)⟩

/-- The gate can be computed with the unconsumed suffix overwritten, a direct
factorization through the coordinates outside that suffix. -/
theorem cleanupGate_erase_suffix {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) :
    cleanupGate T ξ ω j start m ↔
      cleanupGate T ξ (fun i c => if i = j ∧ m ≤ c then 0 else ω i c) j start m := by
  apply cleanupGate_congr_mask
  intro i c hi
  rw [if_neg]
  rintro ⟨hij,hmc⟩
  rcases hi with hne | hlt
  · exact hne hij
  · omega

end MetricMinTest
end

/- ExactFixedPaths -/
section
namespace MetricMinTest

/-- Replay an already specified path of actions, newest first. A stop action
leaves the recorded history unchanged. -/
def fixedHistory {ι : Type} [DecidableEq ι] (ω : ι → ℕ → ℝ) :
    List (Option ι) → List (ι × ℝ)
  | [] => []
  | none :: qs => fixedHistory ω qs
  | some j :: qs =>
    let h := fixedHistory ω qs
    h ++ [(j, ω j (streamCount j h))]

def conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) : List (Option ι) → Prop
  | [] => True
  | q :: qs => T.next ξ (fixedHistory ω qs) = q ∧ conforms T ξ ω qs

theorem hist_of_conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (qs : List (Option ι)) (hc : conforms T ξ ω qs) :
    T.hist ξ ω qs.length = fixedHistory ω qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,hr⟩ := hc
    rw [List.length_cons, Tester.hist, ih hr, hq]
    cases q <;> rfl

theorem conforms_exists {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    ∃ qs : List (Option ι), qs.length = n ∧ conforms T ξ ω qs := by
  induction n with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    obtain ⟨qs,hq,hc⟩ := ih
    refine ⟨T.next ξ (fixedHistory ω qs) :: qs, by simp [hq], rfl,hc⟩

abbrev Tape (ι : Type) := ι → ℕ → ℝ

/-- It is enough to check measurability on each deterministic path; the list of
length-n paths of countable labels is countable. -/
theorem hist_event_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (P : T.Ξ → Tape ι → List (ι × ℝ) → Prop)
    (hP : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | P p.1 p.2 (fixedHistory p.2 qs)})
    (n : ℕ) : MeasurableSet {p : T.Ξ × Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} := by
  have hc : ∀ qs : List (Option ι), MeasurableSet {p : T.Ξ × Tape ι | conforms T p.1 p.2 qs} := by
    intro qs
    induction qs with
    | nil => simp [conforms]
    | cons q qs ih => exact (hnext qs q).inter ih
  have he : {p : T.Ξ × Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} =
      ⋃ qs : List (Option ι), {p : T.Ξ × Tape ι |
        qs.length = n ∧ conforms T p.1 p.2 qs ∧ P p.1 p.2 (fixedHistory p.2 qs)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨qs,hl,hc'⟩ := conforms_exists T p.1 p.2 n
      refine ⟨qs,hl,hc',?_⟩
      rwa [← hist_of_conforms T p.1 p.2 qs hc', hl]
    · rintro ⟨qs,hl,hc',hp⟩
      rwa [← hl, hist_of_conforms T p.1 p.2 qs hc']
  rw [he]
  refine MeasurableSet.iUnion (fun qs => ?_)
  exact ((MeasurableSet.const _)).inter ((hc qs).inter (hP qs))

theorem fixedHistory_labels {ι : Type} [DecidableEq ι] (ω ω' : Tape ι)
    (qs : List (Option ι)) :
    (fixedHistory ω qs).map Prod.fst = (fixedHistory ω' qs).map Prod.fst := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j => simpa [fixedHistory] using congrArg (· ++ [j]) ih

theorem fixedHistory_count_const {ι : Type} [DecidableEq ι] (j : ι)
    (ω ω' : Tape ι) (qs : List (Option ι)) :
    streamCount j (fixedHistory ω qs) = streamCount j (fixedHistory ω' qs) := by
  simpa [streamCount, List.countP_map, Function.comp_def] using
    congrArg (List.countP (fun i => decide (i = j))) (fixedHistory_labels ω ω' qs)

end MetricMinTest
end

/- ExactMeasurableGates -/
section
namespace MetricMinTest

theorem cleanupGate_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (j : ι) (start m : ℕ) :
    MeasurableSet {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} := by
  have hn (k : ℕ) : MeasurableSet {p : T.Ξ × Tape ι |
      T.next p.1 (T.hist p.1 p.2 k) = some j} :=
    hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = some j)
      (fun qs => hnext qs (some j)) k
  have hc (k : ℕ) : MeasurableSet {p : T.Ξ × Tape ι |
      streamCount j (T.hist p.1 p.2 k) = m} := by
    apply hist_event_measurable_of_fixed_paths T hnext (fun _ _ h => streamCount j h = m) _ k
    intro qs
    have he : {p : T.Ξ × Tape ι | streamCount j (fixedHistory p.2 qs) = m} =
        { _p : T.Ξ × Tape ι | streamCount j (fixedHistory (fun _ _ => 0) qs) = m} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [fixedHistory_count_const j p.2 (fun _ _ => 0) qs]
    rw [he]
    exact (MeasurableSet.const _)
  have he : {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} =
      ⋃ n : ℕ, { _p : T.Ξ × Tape ι | start ≤ n} ∩
        {p | T.next p.1 (T.hist p.1 p.2 n) = some j} ∩
        {p | streamCount j (T.hist p.1 p.2 n) = m} ∩
        (⋂ k : ℕ, {p : T.Ξ × Tape ι |
          start ≤ k → k < n → T.next p.1 (T.hist p.1 p.2 k) ≠ some j}) := by
    ext p
    simp only [cleanupGate, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨n,hs,hq,hc',hf⟩
      exact ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
    · rintro ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
      exact ⟨n,hs,hq,hc',hf⟩
  rw [he]
  refine MeasurableSet.iUnion (fun n => (((MeasurableSet.const _).inter (hn n)).inter (hc n)).inter ?_)
  apply MeasurableSet.iInter
  intro k
  by_cases hb : start ≤ k ∧ k < n
  · simp only [hb.1, hb.2, true_implies]
    exact (hn k).compl
  · have hh : {p : T.Ξ × Tape ι | start ≤ k → k < n →
        T.next p.1 (T.hist p.1 p.2 k) ≠ some j} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun ha hb' => (hb ⟨ha,hb'⟩).elim
    rw [hh]
    exact MeasurableSet.univ

theorem measurable_terminal_decision_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (haccept : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true}) :
    MeasurableSet {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  have he : {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} =
      ⋃ n : ℕ, {p : T.Ξ × Tape ι | T.next p.1 (T.hist p.1 p.2 n) = none ∧
         T.accept p.1 (T.hist p.1 p.2 n) = true} := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion (fun n => hist_event_measurable_of_fixed_paths T hnext
    (fun ξ _ h => T.next ξ h = none ∧ T.accept ξ h = true)
    (fun qs => (hnext qs none).inter (haccept qs)) n)

end MetricMinTest
end

/- ExactFixedSlotMeasurable -/
section
namespace MetricMinTest

/-- All sample addresses in a fixed path are constants, regardless of data. -/
def fixedSlots {ι : Type} [DecidableEq ι] : List (Option ι) → List (ι × ℕ)
  | [] => []
  | none :: qs => fixedSlots qs
  | some j :: qs =>
    fixedSlots qs ++ [(j, streamCount j (fixedHistory (fun _ _ => 0) qs))]

theorem fixedHistory_slots {ι : Type} [DecidableEq ι] (ω : Tape ι) (qs : List (Option ι)) :
    fixedHistory ω qs = (fixedSlots qs).map (fun p => (p.1, ω p.1 p.2)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j =>
      simp only [fixedHistory, fixedSlots, List.map_append, List.map_cons, List.map_nil]
      rw [fixedHistory_count_const j ω (fun _ _ => 0) qs]
      rw [← ih]

theorem fixedHistory_length {ι : Type} [DecidableEq ι] (ω : Tape ι) (qs : List (Option ι)) :
    (fixedHistory ω qs).length = (fixedSlots qs).length := by simp [fixedHistory_slots]

theorem measurable_slot {ι Ω : Type} [MeasurableSpace Ω] (ω : Ω → Tape ι)
    (hw : Measurable ω) (j : ι) (k : ℕ) :
    Measurable (fun x => ω x j k) := hw.eval.eval

theorem fixedHistory_tail_getD_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (start t : ℕ) :
    Measurable (fun x => (((fixedHistory (ω x) qs).drop start).map Prod.snd).getD t 0) := by
  simp only [fixedHistory_slots, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_drop, Option.map_map, Function.comp_def]
  cases h : (fixedSlots qs)[start+t]? with
  | none => simpa only [h, Option.map_none, Option.getD_none] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  | some p => simpa only [h, Option.map_some, Option.getD_some] using measurable_slot ω hw p.1 p.2

theorem fixedSlot_sum_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ))
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (slots.map (fun p => score p.1 (ω x p.1 p.2))).sum) := by
  induction slots with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact ((hscore p.1).comp (measurable_slot ω hw p.1 p.2)).add ih

theorem fixedHistory_score_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (t : ℕ)
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (((fixedHistory (ω x) qs).take t).map (fun p => score p.1 p.2)).sum) := by
  simpa only [fixedHistory_slots, ← List.map_take, List.map_map, Function.comp_def] using
    fixedSlot_sum_measurable ω hw ((fixedSlots qs).take t) score hscore

end MetricMinTest
end

/- ExactFixedCleanupMeasurable -/
section
open scoped BigOperators

namespace MetricMinTest.Supplement

/-- Finite search with measurable tests has measurable result fibres. -/
theorem find_fibre_measurable {Ω : Type} [MeasurableSpace Ω] {α : Type}
    (xs : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (q : Option α) :
    MeasurableSet {x | xs.find? (test x) = q} := by
  induction xs with
  | nil =>
    change MeasurableSet { _x : Ω | none = q}
    exact (MeasurableSet.const _)
  | cons i xs ih =>
    have he : {x | (i :: xs).find? (test x) = q} =
        ({x | test x i = true} ∩ {_x : Ω | some i = q}) ∪
        ({x | test x i = true}ᶜ ∩ {x | xs.find? (test x) = q}) := by
      ext x
      cases h : test x i <;> simp [List.find?_cons,h]
    rw [he]
    exact ((ht i).inter (MeasurableSet.const _)).union ((ht i).compl.inter ih)

/-- A list-valued observation process need not be given a measurable-space instance.
For a fixed trace it suffices to measure each observed coordinate. -/
theorem seqStatus_fibre_measurable {Ω ι : Type} [MeasurableSpace Ω]
    (tests : List (ι × ℝ × ℝ × ℝ × ℕ)) (xs : Ω → List ℝ) (L : ℕ)
    (hlen : ∀ x, (xs x).length = L)
    (hxs : ∀ t, Measurable (fun x => (xs x).getD t 0)) (target : ι ⊕ Bool) :
    MeasurableSet {x | seqStatus tests (xs x) = target} := by
  classical
  induction tests generalizing xs L with
  | nil =>
    change MeasurableSet {_x : Ω | Sum.inr true = target}
    exact (MeasurableSet.const _)
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    let pass (x : Ω) (n : ℕ) :=
      decide (n ≤ (xs x).length ∧ β ≤ oneStreamStat η a (fun t => (xs x).getD t 0) n)
    let hit (x : Ω) := (List.range' 1 N).find? (pass x)
    have hhit (q : Option ℕ) : MeasurableSet {x | hit x = q} := by
      apply find_fibre_measurable _ pass
      intro n
      have hm : Measurable (fun x => oneStreamStat η a (fun t => (xs x).getD t 0) n) := by
        unfold oneStreamStat
        fun_prop
      simp only [pass, decide_eq_true_eq, hlen]
      exact (MeasurableSet.const (n ≤ L)).inter (measurableSet_le measurable_const hm)
    let event : Option ℕ → Set Ω := fun q =>
      {x | q = hit x} ∩
        match q with
        | some m => {x | seqStatus qs ((xs x).drop m) = target}
        | none => { _x | (if N ≤ L then Sum.inr false else Sum.inl j) = target}
    have he : {x | seqStatus ((j,a,η,β,N) :: qs) (xs x) = target} = ⋃ q, event q := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, event, Set.mem_inter_iff]
      constructor
      · intro hx
        refine ⟨hit x, rfl, ?_⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target at hx
        rw [hlen] at hx
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hx
      · rintro ⟨q,rfl,hq⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target
        rw [hlen]
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hq
    rw [he]
    refine MeasurableSet.iUnion (fun q => ?_)
    apply (show MeasurableSet {x | q = hit x} by simpa only [eq_comm] using hhit q).inter
    cases q with
    | none => exact (MeasurableSet.const _)
    | some m =>
      apply ih _ (L-m) (fun x => by simp [hlen])
      intro t
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop] using hxs (m+t)

end MetricMinTest.Supplement
end

/- ExactFixedFilterMeasurable -/
section
namespace MetricMinTest.Supplement

theorem filter_fibre_measurable {Ω α : Type} [MeasurableSpace Ω]
    (ord : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (ys : List α) :
    MeasurableSet {x | ord.filter (test x) = ys} := by
  induction ord generalizing ys with
  | nil =>
    change MeasurableSet {_x : Ω | [] = ys}
    exact (MeasurableSet.const _)
  | cons j js ih =>
    have hcons : MeasurableSet {x | j :: js.filter (test x) = ys} := by
      cases ys with
      | nil =>
        have he : {x | j :: js.filter (test x) = []} = (∅ : Set Ω) := by ext; simp
        rw [he]
        exact MeasurableSet.empty
      | cons i is =>
        have he : {x | j :: js.filter (test x) = i :: is} =
            { _x : Ω | j = i} ∩ {x | js.filter (test x) = is} := by ext; simp
        rw [he]
        exact (MeasurableSet.const _).inter (ih is)
    have he : {x | (j :: js).filter (test x) = ys} =
        ({x | test x j = true} ∩ {x | j :: js.filter (test x) = ys}) ∪
        ({x | test x j = true}ᶜ ∩ {x | js.filter (test x) = ys}) := by
      ext x
      cases hh : test x j <;> simp [List.filter_cons,hh]
    rw [he]
    exact ((ht j).inter hcons).union ((ht j).compl.inter (ih ys))

/-- If every fibre of a countable-valued parameter is measurable, replacing a
deterministic parameter of a computation by that selector preserves measurable
output fibres. -/
theorem fibre_measurable_bind {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (result : I → Ω → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i})
    (hresult : ∀ i y, MeasurableSet {x | result i x = y}) (y : Y) :
    MeasurableSet {x | result (choice x) x = y} := by
  have he : {x | result (choice x) x = y} =
      ⋃ i, {x | choice x = i} ∩ {x | result i x = y} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨choice x,rfl,h⟩, fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hchoice i).inter (hresult i y))

theorem fibre_measurable_comp {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (f : I → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i}) (y : Y) :
    MeasurableSet {x | f (choice x) = y} :=
  fibre_measurable_bind choice (fun i _ => f i) hchoice (fun _ _ => (MeasurableSet.const _)) y

end MetricMinTest.Supplement
end

/- ExactTwoPhaseMeasurable -/
section
namespace MetricMinTest.Supplement

/-- On each fixed path the exact test's next action and decision are Borel
functions of the seed and observation coordinates. -/
theorem twoPhase_fixed_path_fibres {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (qs : List (Option ι)) :
    let T := twoPhase d γ δ Z r w ord
    (∀ q : Option ι, MeasurableSet {p : T.Ξ × Tape ι |
       T.next p.1 (fixedHistory p.2 qs) = q}) ∧
    MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true} := by
  classical
  intro T
  let Ω := (ℕ → ι) × Tape ι
  let h (p : Ω) := fixedHistory p.2 qs
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let H := (fixedSlots qs).length
  let score (z j : ι) (x : ℝ) :=
    max (γ - r - d z j) 0 * (x - r - d z j) - (max (γ - r - d z j) 0)^2 / 2
  let stat (z : ι) (h : List (ι × ℝ)) (t : ℕ) :=
    ((h.take t).map (fun p => score z p.1 p.2)).sum
  let pass (p : Ω) (z : ι) := decide (z ∈ Z ∧ ∀ t ≤ T1, stat z ((h p).take T1) t < L')
  let survivors (p : Ω) := ord.filter (pass p)
  let testsFor (xs : List ι) : List (ι × ℝ × ℝ × ℝ × ℕ) :=
    xs.map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log (xs.length : ℝ))⌉₊))
  let obs (p : Ω) := ((h p).drop T1).map Prod.snd
  have hh (p : Ω) : (h p).length = H := fixedHistory_length p.2 qs
  have ht (z : ι) : MeasurableSet {p : Ω | pass p z = true} := by
    have he : {p : Ω | pass p z = true} =
        {_p : Ω | z ∈ Z} ∩ (⋂ t : ℕ, {p : Ω |
          t ≤ T1 → stat z ((h p).take T1) t < L'}) := by
      ext p
      simp [pass]
    rw [he]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter (fun t => ?_))
    by_cases hT : t ≤ T1
    · have hM : Measurable (fun p : Ω => stat z ((h p).take T1) t) := by
        change Measurable (fun p : Ω => ((((h p).take T1).take t).map
          (fun p => score z p.1 p.2)).sum)
        simp only [List.take_take]
        exact fixedHistory_score_measurable Prod.snd measurable_snd qs (min t T1) (score z)
          (fun j => by unfold score; fun_prop)
      simpa only [hT, true_implies] using measurableSet_lt hM measurable_const
    · simp [hT]
  have hstatus (s : ι ⊕ Bool) : MeasurableSet {p : Ω |
      seqStatus (testsFor (survivors p)) (obs p) = s} := by
    apply fibre_measurable_bind survivors (fun xs p => seqStatus (testsFor xs) (obs p))
    · exact filter_fibre_measurable ord pass ht
    · intro xs v
      exact seqStatus_fibre_measurable (testsFor xs) obs (H-T1)
        (fun p => by simp only [obs, List.length_map, List.length_drop, hh])
        (fixedHistory_tail_getD_measurable Prod.snd measurable_snd qs T1) v
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < T1 then some (p.1 (h p).length)
      else (seqStatus (testsFor (survivors p)) (obs p)).elim some (fun _ => none)) = q}
    simp only [hh]
    by_cases hshort : H < T1
    · simp only [hshort, if_true]
      apply fibre_measurable_comp (fun p : Ω => p.1 H) some _ q
      intro j
      have hm : Measurable (fun p : Ω => p.1 H) := measurable_fst.eval
      change MeasurableSet ((fun p : Ω => p.1 H) ⁻¹' {j})
      exact hm (measurableSet_singleton j)
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim some (fun _ => none))
        hstatus q
  · change MeasurableSet {p : Ω | (if (h p).length < T1 then false
       else (seqStatus (testsFor (survivors p)) (obs p)).elim (fun _ => false) id) = true}
    simp only [hh]
    by_cases hshort : H < T1
    · simp [hshort]
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim (fun _ => false) id)
        hstatus true

theorem twoPhase_cleanupGate_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (j : ι) (start m : ℕ) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} := by
  intro T
  exact cleanupGate_measurable_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1) j start m

theorem twoPhase_terminal_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  intro T
  exact measurable_terminal_decision_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).2)

end MetricMinTest.Supplement
end

/- ExactCleanupIndependence -/
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

/-- A seed-dependent gate can be integrated without conditioning on a point.
Independence is proved on every tape section and then lifted by the product law. -/
theorem prod_gate_and_tape_event {Seed TapeSpace : Type}
    [MeasurableSpace Seed] [MeasurableSpace TapeSpace]
    (ν : Measure Seed) (μ : Measure TapeSpace) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (G : Set (Seed × TapeSpace)) (C : Set TapeSpace)
    (hG : MeasurableSet G) (hC : MeasurableSet C)
    (hind : ∀ s, μ ((Prod.mk s ⁻¹' G) ∩ C) = μ (Prod.mk s ⁻¹' G) * μ C) :
    (ν.prod μ) (G ∩ (Prod.snd ⁻¹' C)) = (ν.prod μ) G * (ν.prod μ) (Prod.snd ⁻¹' C) := by
  have hpre (s : Seed) : Prod.mk s ⁻¹' (Prod.snd ⁻¹' C) = C := rfl
  have hCprod : (ν.prod μ) (Prod.snd ⁻¹' C) = μ C := by
    rw [Measure.prod_apply (measurable_snd hC)]
    simp_rw [hpre, lintegral_const, measure_univ, mul_one]
  rw [hCprod, Measure.prod_apply (hG.inter (measurable_snd hC)), Measure.prod_apply hG]
  simp_rw [Set.preimage_inter, hpre, hind]
  exact lintegral_mul_const' (μ C) _ (measure_ne_top μ C)

theorem cleanupGate_independent_crossing_on_tape {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (μ : Measure (Tape ι))
    (hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ)
    (j : ι) (start m : ℕ) (a η β : ℝ)
    (hG : MeasurableSet {ω : Tape ι | cleanupGate T ξ ω j start m}) :
    let G : Set (Tape ι) := {ω | cleanupGate T ξ ω j start m}
    let C : Set (Tape ι) := {ω | ∃ n : ℕ, 1 ≤ n ∧ β ≤
      oneStreamStat η a (fun t => ω j (m+t)) n}
    μ (G ∩ C) = μ G * μ C := by
  classical
  intro G C
  let R : Set (ι × ℕ) := {i | i.1 = j ∧ m ≤ i.2}
  let S := Rᶜ
  let fill (v : S → ℝ) (i : ι) (k : ℕ) := if h : (i,k) ∈ S then v ⟨(i,k),h⟩ else 0
  let suffix (v : R → ℝ) (t : ℕ) := v ⟨(j,m+t),rfl,Nat.le_add_right _ _⟩
  let A : Set (S → ℝ) := fill ⁻¹' G
  let B : Set (R → ℝ) := suffix ⁻¹' {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    by_cases h : (i,k) ∈ S
    · simpa only [fill, dif_pos h] using (measurable_pi_apply (⟨(i,k),h⟩ : S))
    · simp [fill,h]
  have hsuffix : Measurable suffix := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have heG : G = (fun (ω : Tape ι) (i : S) => ω i.1.1 i.1.2) ⁻¹' A := by
    ext ω
    change cleanupGate T ξ ω j start m ↔ cleanupGate T ξ (fill (fun i : S => ω i.1.1 i.1.2)) j start m
    apply cleanupGate_congr_mask
    intro i c hi
    have hh : (i,c) ∈ S := by
      change ¬ (i = j ∧ m ≤ c)
      rintro ⟨he,hmc⟩
      rcases hi with hn | hl
      · exact hn he
      · omega
    simp [fill, hh]
  have heC : C = (fun (ω : Tape ι) (i : R) => ω i.1.1 i.1.2) ⁻¹' B := rfl
  rw [heG,heC]
  exact coordinate_blocks_event_product μ (fun (p : ι × ℕ) (ω : Tape ι) => ω p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hind
    S R disjoint_compl_left A B (hfill hG) (hsuffix (stream_crossing_measurable η a β))

end MetricMinTest.Supplement
end

/- ExactStreamSegment -/
section
namespace MetricMinTest

/-- Within a block of identically labelled queries, the pre-query stream clock
advances exactly by the position inside that block. -/
theorem labelled_prefix_count {ι : Type} [DecidableEq ι] (h : List (ι × ℝ))
    (j : ι) (start t : ℕ) (hbound : start + t ≤ h.length)
    (labels : ∀ k, k < t → ∀ hk : start + k < h.length, h[start + k].1 = j) :
    (h.take (start+t)).countP (fun p => decide (p.1 = j)) =
      (h.take start).countP (fun p => decide (p.1 = j)) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, List.take_succ_eq_append_getElem (by omega), List.countP_append]
    rw [ih (by omega) (fun k hk hz => labels k (by omega) hz)]
    have hj := labels t (Nat.lt_succ_self t) (by omega)
    simp [hj, Nat.add_assoc]

/-- Every sample in a known labelled block is a contiguous suffix sample of the
named stream, with its starting index equal to the number already consumed. -/
theorem hist_stream_segment {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (j : ι) (start len : ℕ)
    (_hbound : start + len ≤ (T.hist ξ ω N).length)
    (labels : ∀ k, k < len → ∀ hk : start+k < (T.hist ξ ω N).length,
      (T.hist ξ ω N)[start+k].1 = j) :
    ∀ k, k < len → ∀ hk : start+k < (T.hist ξ ω N).length,
      (T.hist ξ ω N)[start+k].2 =
        ω j (((T.hist ξ ω N).take start).countP (fun p => decide (p.1 = j)) + k) := by
  intro k hk hkn
  have hh := hist_coordinate T ξ ω N (start+k) hkn
  dsimp only at hh
  rw [labels k hk hkn] at hh
  rw [labelled_prefix_count _ j start k (by omega) (fun t ht hz => labels t (by omega) hz)] at hh
  exact hh

end MetricMinTest
end

/- ExactReplay -/
section
namespace MetricMinTest

/-- Each position in a recorded history was requested by the tester at its
corresponding earlier prefix. -/
theorem hist_replay_label {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    T.next ξ (h.take k) = some h[k].1 := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simpa using hj

end MetricMinTest
end

/- ExactLabelledAcceptance -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- An accepted run must provide crossing evidence for each target: either the
screening statistic crossed by its horizon or that target's bounded cleanup did. -/
theorem twoPhase_accept_forces_labelled_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
  (∃ q ∈ tests (h.take T1), q.1 = z ∧ ∃ k n : ℕ,
    1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ ((h.drop T1).map Prod.snd).length ∧
    q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n ∧
    ∀ t, t < n → ∀ ht : T1+k+t < h.length, h[T1+k+t].1 = z) := by
  intro h L' T1 stat survivors tests
  by_cases hh : ∃ t ≤ T1, L' ≤ stat z (h.take T1) t
  · exact Or.inl hh
  · right
    have hzsurvive : z ∈ survivors (h.take T1) := by
      change z ∈ ord.filter _
      rw [List.mem_filter]
      refine ⟨hord, decide_eq_true ?_⟩
      exact ⟨hz, fun t ht => lt_of_not_ge (fun hx => hh ⟨t,ht,hx⟩)⟩
    let q : Test ι := (z, r, γ - r, L',
      ⌈32 * ((γ - r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊)
    have hq : q ∈ tests (h.take T1) := List.mem_map.mpr ⟨z,hzsurvive,rfl⟩
    change (if h.length < T1 then false else
      (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
      = true at hacc
    split at hacc
    · contradiction
    · have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr true := by
        cases hh : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
        | inl j => simp only [hh, Sum.elim_inl, Bool.false_eq_true] at hacc
        | inr b => exact congrArg Sum.inr (by simpa only [hh, Sum.elim_inr, id_eq] using hacc)
      obtain ⟨k,n,hn,hN,hkn,hstat,hactive⟩ := seqStatus_accept_has_active_interval _ _ hrun q hq
      refine ⟨q,hq,rfl,k,n,hn,hN,hkn,hstat,?_⟩
      intro t ht hv
      have hreplay := hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
      change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
      change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
        else (seqStatus (tests ((h.take (T1+k+t)).take T1))
          (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
      have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
      rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
        List.drop_take, List.map_take] at hreplay
      have he : T1+k+t-T1 = k+t := by omega
      rw [he, hactive t ht] at hreplay
      exact (Option.some.inj hreplay).symm

end MetricMinTest.Supplement
end

/- ExactStatReplay -/
section
open scoped BigOperators

namespace MetricMinTest.Supplement

/-- On a contiguous block of queries to one target, the clean-up statistic is
the statistic on that target's original stream at its current stream offset. -/
theorem oneStreamStat_hist_tail {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (j : ι) (start n : ℕ) (η a : ℝ)
    (hb : start+n ≤ (T.hist ξ ω N).length)
    (labels : ∀ t, t < n → ∀ ht : start+t < (T.hist ξ ω N).length,
      (T.hist ξ ω N)[start+t].1 = j) :
    oneStreamStat η a (fun t => (((T.hist ξ ω N).drop start).map Prod.snd).getD t 0) n =
      oneStreamStat η a (fun t => ω j (((T.hist ξ ω N).take start).countP (fun p => decide (p.1 = j)) + t)) n := by
  unfold oneStreamStat
  congr 2
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have htlen : t < (((T.hist ξ ω N).drop start).map Prod.snd).length := by simp; omega
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlen]
  simp only [Option.getD_some, List.getElem_map, List.getElem_drop]
  exact congrArg (fun x : ℝ => x-a) (hist_stream_segment T ξ ω N j start n hb labels t ht' (by omega))

end MetricMinTest.Supplement
end

/- ExactFirstActiveInterval -/
section
namespace MetricMinTest.Supplement

theorem seqStatus_accept_has_first_active_interval {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr true) (q : Test ι) (hq : q ∈ tests)
    (hnd : (tests.map Prod.fst).Nodup) :
    ∃ k n : ℕ, 1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ xs.length ∧
      q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1 (fun t => (xs.drop k).getD t 0) n ∧
      (∀ t, t < n → seqStatus tests (xs.take (k+t)) = Sum.inl q.1) ∧
      (∀ t, t < k → seqStatus tests (xs.take t) ≠ Sum.inl q.1) := by
  classical
  induction tests generalizing xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases p with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus ps (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      split at h <;> cases h
    | some m =>
      have hres := List.find?_some hf
      have hb : m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m :=
        of_decide_eq_true hres
      have hm := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
      have hmN : m ≤ N := by omega
      rcases List.mem_cons.mp hq with he | hmem
      · subst q
        refine ⟨0,m,hm.1,hmN,by omega,by simpa using hb.2,?_,fun t ht => by omega⟩
        intro t ht
        rw [Nat.zero_add]
        have hnone := firstCrossing_take a η β N xs m t hf
        rw [if_neg (Nat.not_le.mpr ht)] at hnone
        exact seqStatus_cons_pending j a η β N ps _ hnone (by simp; omega)
      · rw [seqStatus_cons_crossing j a η β N ps xs m hf] at h
        have hnd' : j ∉ ps.map Prod.fst ∧ (ps.map Prod.fst).Nodup := by simpa using hnd
        have hne : j ≠ q.1 := fun hh => hnd'.1 (hh ▸ List.mem_map.mpr ⟨q,hmem,rfl⟩)
        obtain ⟨k,n,hn,hN,hkn,hex,hqs,hfirst⟩ := ih (xs.drop m) h hmem hnd'.2
        refine ⟨m+k,n,hn,hN,?_,?_,?_,?_⟩
        · simp only [List.length_drop] at hkn
          omega
        · simpa only [List.drop_drop, Nat.add_comm] using hex
        · intro t ht
          have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
          rw [if_pos (by omega)] at hsome
          rw [seqStatus_cons_crossing j a η β N ps _ m hsome, List.drop_take]
          have he : m + k + t - m = k+t := by omega
          rw [he]
          exact hqs t ht
        · intro t ht
          by_cases htm : t < m
          · have hnone := firstCrossing_take a η β N xs m t hf
            rw [if_neg (Nat.not_le.mpr htm)] at hnone
            rw [seqStatus_cons_pending j a η β N ps _ hnone (by simp; omega)]
            exact fun he => hne (Sum.inl.inj he)
          · have hsome := firstCrossing_take a η β N xs m t hf
            rw [if_pos (by omega)] at hsome
            rw [seqStatus_cons_crossing j a η β N ps _ m hsome, List.drop_take]
            exact hfirst (t-m) (by omega)

end MetricMinTest.Supplement
end

/- ExactHistPrefixes -/
section
namespace MetricMinTest

theorem hist_length_le_or_stopped {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    (T.hist ξ ω n).length ≤ n ∧
      ((T.hist ξ ω n).length < n → T.next ξ (T.hist ξ ω n) = none) := by
  induction n with
  | zero => simp [Tester.hist]
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none => simpa [Tester.hist, hq] using ih.1.trans (Nat.le_succ n)
    | some j =>
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := ih.2 (by omega)
        rw [hq] at hstop
        cases hstop
      simp [Tester.hist, hq, hlen]

/-- Every prefix up to the number of observations recorded is the actual history
at that many steps, even if an accepted run was later padded with no-ops. -/
theorem hist_take_eq_hist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N k : ℕ) (hk : k ≤ (T.hist ξ ω N).length) :
    (T.hist ξ ω N).take k = T.hist ξ ω k := by
  induction N with
  | zero =>
    have : k = 0 := by simpa [Tester.hist] using hk
    subst k
    rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      simp only [Tester.hist, hq] at hk ⊢
      exact ih hk
    | some j =>
      have hh := hist_length_le_or_stopped T ξ ω n
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := hh.2 (by omega)
        rw [hq] at hstop
        cases hstop
      by_cases hpre : k ≤ (T.hist ξ ω n).length
      · rw [Tester.hist, hq, List.take_append_of_le_length hpre]
        exact ih hpre
      · have : k = n+1 := by
          simp [Tester.hist, hq, hlen] at hk
          omega
        subst k
        exact List.take_of_length_le (hist_length_le_or_stopped T ξ ω (n+1)).1

end MetricMinTest
end

/- ExactGatedAcceptance -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- An accepted run must provide crossing evidence for each target: either the
screening statistic crossed by its horizon or that target's bounded cleanup did. -/
theorem twoPhase_accept_forces_gated_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord) (hnd : ord.Nodup)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
  (∃ q ∈ tests (h.take T1), q.1 = z ∧ ∃ k n : ℕ,
    1 ≤ n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ ((h.drop T1).map Prod.snd).length ∧
    q.2.2.2.1 ≤ oneStreamStat q.2.2.1 q.2.1
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n ∧
    (∀ t, t < n → ∀ ht : T1+k+t < h.length, h[T1+k+t].1 = z) ∧
    cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 (streamCount z (h.take (T1+k)))) := by
  intro h L' T1 stat survivors tests
  by_cases hh : ∃ t ≤ T1, L' ≤ stat z (h.take T1) t
  · exact Or.inl hh
  · right
    have hzsurvive : z ∈ survivors (h.take T1) := by
      change z ∈ ord.filter _
      rw [List.mem_filter]
      refine ⟨hord, decide_eq_true ?_⟩
      exact ⟨hz, fun t ht => lt_of_not_ge (fun hx => hh ⟨t,ht,hx⟩)⟩
    let q : Test ι := (z, r, γ - r, L',
      ⌈32 * ((γ - r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊)
    have hq : q ∈ tests (h.take T1) := List.mem_map.mpr ⟨z,hzsurvive,rfl⟩
    change (if h.length < T1 then false else
      (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
      = true at hacc
    split at hacc
    · contradiction
    · have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr true := by
        cases hh : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
        | inl j => simp only [hh, Sum.elim_inl, Bool.false_eq_true] at hacc
        | inr b => exact congrArg Sum.inr (by simpa only [hh, Sum.elim_inr, id_eq] using hacc)
      have htestnd : ((tests (h.take T1)).map Prod.fst).Nodup := by
        change ((survivors (h.take T1)).map _).map Prod.fst |>.Nodup
        rw [List.map_map]
        change ((survivors (h.take T1)).map id).Nodup
        rw [List.map_id]
        exact hnd.filter _
      obtain ⟨k,n,hn,hN,hkn,hstat,hactive,hfirst⟩ :=
        seqStatus_accept_has_first_active_interval _ _ hrun q hq htestnd
      refine ⟨q,hq,rfl,k,n,hn,hN,hkn,hstat,?_,?_⟩
      · intro t ht hv
        have hreplay := hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
        change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
        change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
          else (seqStatus (tests ((h.take (T1+k+t)).take T1))
            (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
        have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
        rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
          List.drop_take, List.map_take] at hreplay
        have he : T1+k+t-T1 = k+t := by omega
        rw [he, hactive t ht] at hreplay
        exact (Option.some.inj hreplay).symm

      · have hk : T1+k ≤ h.length := by
          simp only [List.length_map, List.length_drop] at hkn
          omega
        have hnext (u : ℕ) (hu : T1+u ≤ h.length) :
            (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω (T1+u)) =
            (seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u)).elim some (fun _ => none) := by
          rw [← hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+u) hu]
          change (if (h.take (T1+u)).length < T1 then some (ξ (h.take (T1+u)).length)
            else (seqStatus (tests ((h.take (T1+u)).take T1))
              (((h.take (T1+u)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _
          have hr : ¬ (h.take (T1+u)).length < T1 := by rw [List.length_take]; omega
          rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+u),
            List.drop_take, List.map_take, Nat.add_sub_cancel_left]
        refine ⟨T1+k, by omega, ?_, ?_, ?_⟩
        · rw [hnext k hk]
          have hc := hactive 0 (by omega)
          simp only [Nat.add_zero] at hc
          rw [hc]
          rfl
        · rw [hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+k) hk]
        · intro v hv hlt hbad
          let u := v-T1
          have he : T1+u = v := by dsimp [u]; omega
          rw [← he, hnext u (by omega)] at hbad
          apply hfirst u (by omega)
          cases hx : seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u) with
          | inl i =>
            rw [hx] at hbad
            exact congrArg Sum.inl (Option.some.inj hbad)
          | inr b => rw [hx] at hbad; cases hbad

end MetricMinTest.Supplement
end

/- ExactNullEvent -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- Each accepted target either crossed in screening or crossed on the original
observation stream after skipping precisely its observations already consumed. -/
theorem twoPhase_accept_subset_of_gated_stream_crossings {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord) (hnd : ord.Nodup)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
    (∃ m : ℕ, cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 m ∧
      ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r (fun t => ω z (m+t)) n) := by
  intro h L' T1 stat survivors tests
  rcases twoPhase_accept_forces_gated_crossing d γ δ Z r w ord ξ ω N z hz hord hnd hacc with hs | hc
  · exact Or.inl hs
  · right
    obtain ⟨q,hq,hqz,k,n,hn,hN,hkn,he,hlabels,hgate⟩ := hc
    change q ∈ tests (h.take T1) at hq
    obtain ⟨qz,hmem,hqeq⟩ := List.mem_map.mp hq
    subst q
    change qz = z at hqz
    subst qz
    change L' ≤ oneStreamStat (γ-r) r
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n at he
    change k+n ≤ ((h.drop T1).map Prod.snd).length at hkn
    have hl : T1+k+n ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    refine ⟨streamCount z (h.take (T1+k)), hgate, n, hn, ?_⟩
    rw [← List.map_drop, List.drop_drop] at he
    have heq := oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N z (T1+k) n
      (γ-r) r hl hlabels
    exact heq ▸ he

end MetricMinTest.Supplement
end

/- ExactNullProbabilityAssembly -/
section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- Assemble the null error bound from the screening bound and the bound on
an ordinary one-stream crossing. The actual history, independently sampled
tapes, and data-dependent start are all accounted for by this theorem. -/
theorem twoPhase_null_bound_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (j : ι) (hj : j ∈ Z) (hord : j ∈ ord) (hnd : ord.Nodup)
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed]
    (e₁ e₂ : ℝ≥0∞) :
    let T := twoPhase d γ δ Z r w ord
    let L' := Real.log (2 / δ)
    let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
    let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
    let S : Set ((ℕ → ι) × Tape ι) := {p | ∃ t ≤ T1, L' ≤
      (((T.hist p.1 p.2 T1).take t).map (fun q =>
      max (γ - r - d j q.1) 0 * (q.2 - r - d j q.1) -
      (max (γ - r - d j q.1) 0)^2 / 2)).sum}
    (seed.prod σ) S ≤ e₁ →
    Measure.infinitePi (fun _ : ℕ => ν j)
      {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r xs n} ≤ e₂ →
    (seed.prod σ) {p : (ℕ → ι) × Tape ι | ∃ n : ℕ,
      T.accept p.1 (T.hist p.1 p.2 n) = true} ≤ e₁+e₂ := by
  classical
  intro T L' T1 σ S hs hc
  let G (m : ℕ) : Set ((ℕ → ι) × Tape ι) := {p | cleanupGate T p.1 p.2 j T1 m}
  let C₀ (m : ℕ) : Set (Tape ι) := {ω | ∃ n : ℕ, 1 ≤ n ∧ L' ≤
    oneStreamStat (γ-r) r (fun t => ω j (m+t)) n}
  let C (m : ℕ) : Set ((ℕ → ι) × Tape ι) := Prod.snd ⁻¹' C₀ m
  have hG (m : ℕ) : MeasurableSet (G m) := twoPhase_cleanupGate_measurable d γ δ Z r w ord j T1 m
  have hGd : Pairwise (Disjoint on G) := by
    intro m n hne
    refine Set.disjoint_left.2 ?_
    intro p hm hn
    exact hne (cleanupGate_offset_unique T p.1 p.2 j T1 m n hm hn)
  have hTape : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) σ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => ν j)
      (fun _ _ => measurable_id)
  have hC₀ (m : ℕ) : MeasurableSet (C₀ m) := by
    let f : Tape ι → (ℕ → ℝ) := fun ω t => ω j (m+t)
    have hf : Measurable f := measurable_pi_lambda _
      (fun t => (measurable_pi_apply (m+t)).comp (measurable_pi_apply j))
    change MeasurableSet (f ⁻¹' {xs | ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r xs n})
    exact hf (stream_crossing_measurable (γ-r) r L')
  have hind (k : ℕ) : (seed.prod σ) (G k ∩ C k) =
      (seed.prod σ) (G k) * (seed.prod σ) (C k) := by
    apply prod_gate_and_tape_event seed σ (G k) (C₀ k) (hG k) (hC₀ k)
    intro ξ
    exact cleanupGate_independent_crossing_on_tape T ξ σ hTape j T1 k r (γ-r) L'
      ((measurable_const.prodMk measurable_id) (hG k))
  have hcross (m : ℕ) : (seed.prod σ) (C m) ≤ e₂ := by
    rw [Measure.prod_apply (measurable_snd (hC₀ m))]
    change (∫⁻ _ : ℕ → ι, σ (C₀ m) ∂seed) ≤ e₂
    rw [lintegral_const, measure_univ, mul_one]
    let B : Set (ℕ → ℝ) := {xs | ∃ n : ℕ, 1 ≤ n ∧ L' ≤
      oneStreamStat (γ-r) r (fun t => xs (m+t)) n}
    have hB : MeasurableSet B := by
      let f : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
      have hf : Measurable f := measurable_pi_lambda _ (fun t => measurable_pi_apply (m+t))
      change MeasurableSet (f ⁻¹' {xs | ∃ n : ℕ, 1 ≤ n ∧ L' ≤ oneStreamStat (γ-r) r xs n})
      exact hf (stream_crossing_measurable (γ-r) r L')
    change σ ((fun ω : Tape ι => ω j) ⁻¹' B) ≤ e₂
    rw [← Measure.map_apply (measurable_pi_apply j) hB]
    change (Measure.infinitePi (fun k => Measure.infinitePi (fun _ : ℕ => ν k))).map
      (fun ω : Tape ι => ω j) B ≤ e₂
    rw [Measure.infinitePi_map_eval, iid_tail_crossing_measure]
    exact hc
  apply two_stage_false_acceptance_bound (seed.prod σ) (by simp) _ S G C _ _ _ hs hG hGd hind hcross
  intro p hp
  obtain ⟨N,hacc⟩ := hp
  have hlen : T1 ≤ (T.hist p.1 p.2 N).length := by
    by_contra hn
    change (if (T.hist p.1 p.2 N).length < T1 then false else _) = true at hacc
    rw [if_pos (Nat.lt_of_not_ge hn)] at hacc
    cases hacc
  rcases twoPhase_accept_subset_of_gated_stream_crossings d γ δ Z r w ord p.1 p.2 N
      j hj hord hnd hacc with hscreen | hcleanup
  · left
    obtain ⟨t,ht,he⟩ := hscreen
    refine ⟨t,ht,?_⟩
    change L' ≤ (((((T.hist p.1 p.2 N).take T1).take t).map (fun q =>
      max (γ - r - d j q.1) 0 * (q.2 - r - d j q.1) -
      (max (γ - r - d j q.1) 0)^2 / 2)).sum) at he
    rwa [hist_take_eq_hist T p.1 p.2 N T1 hlen] at he
  · right
    obtain ⟨m,hm,hc'⟩ := hcleanup
    exact Set.mem_iUnion.2 ⟨m,hm,hc'⟩

end MetricMinTest.Supplement
end

/- ExactScreenStatBridge -/
section
open scoped BigOperators

namespace MetricMinTest.Supplement

/-- The first-phase tape consumed by the tester is exactly the tape used by
the published screening-statistic lemma, even for repeated draw labels. -/
theorem screen_history_eq_stat {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (ξ : (twoPhase d γ δ Z r w ord).Ξ) (ω : Tape ι) (z : ι) :
    let T := twoPhase d γ δ Z r w ord
    let T1 : ℕ := ⌈(8 * Real.log (2 / δ) + 16 * Real.log (regionRatio d γ Z r)) *
      regionWorkload d γ Z r⌉₊
    ∀ t ≤ T1,
      ((((T.hist ξ ω T1).take t).map (fun q =>
      max (γ - r - d z q.1) 0 * (q.2 - r - d z q.1) -
      (max (γ - r - d z q.1) 0)^2 / 2)).sum) = screenStat d γ r z ξ ω t := by
  intro T T1
  let I : ℕ → ι := ξ
  let h (n : ℕ) := T.hist ξ ω n
  let score (q : ι × ℝ) : ℝ := max (γ - r - d z q.1) 0 * (q.2 - r - d z q.1) -
    (max (γ - r - d z q.1) 0)^2 / 2
  have step (n : ℕ) (hn : n < T1) (hl : (h n).length = n) :
      h (n+1) = h n ++ [(ξ n, ω (ξ n) (streamCount (ξ n) (h n)))] := by
    have hnext : T.next ξ (h n) = some (ξ n) := by
      change ((twoPhase d γ δ Z r w ord).next ξ (h n)) = _
      unfold twoPhase
      dsimp only
      rw [hl, if_pos hn]
    change T.hist ξ ω (n+1) = _
    rw [Tester.hist, hnext]
    rfl
  have length_eq (n : ℕ) (hn : n ≤ T1) : (h n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [step n (by omega) (ih (by omega))]
      simp [ih (by omega : n ≤ T1)]
  have clock (n : ℕ) (hn : n ≤ T1) (i : ι) :
      streamCount i (h n) = ((Finset.range n).filter (fun k => I k = i)).card := by
    induction n with
    | zero => simp [h, Tester.hist, streamCount]
    | succ n ih =>
      rw [step n (by omega) (length_eq n (by omega))]
      simp only [streamCount, List.countP_append, List.countP_cons, List.countP_nil, zero_add,
        decide_eq_true_eq]
      change streamCount i (h n) + (if ξ n = i then 1 else 0) = _
      rw [ih (by omega), Finset.range_add_one, Finset.filter_insert]
      change _ + (if I n = i then 1 else 0) = _
      by_cases he : I n = i
      · simp [he]
      · simp [he]
  have hsum (t : ℕ) (ht : t ≤ T1) :
      ((h t).map score).sum = screenStat d γ r z ξ ω t := by
    induction t with
    | zero => simp [h, Tester.hist, screenStat]
    | succ t ih =>
      rw [step t (by omega) (length_eq t (by omega)), List.map_append, List.sum_append,
        ih (by omega), clock t (by omega)]
      simp only [screenStat, Finset.sum_range_succ, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, screenObs, score]
      rfl
  intro t ht
  change (((h T1).take t).map score).sum = _
  rw [hist_take_eq_hist T ξ ω T1 t (by simpa [h, length_eq T1 le_rfl] using ht)]
  exact hsum t ht

end MetricMinTest.Supplement
end

/- ExactNullFromPaperBounds -/
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- Strengthen the finite-horizon form of A.1 to the increasing union over
all possible horizons, without spending any additional error probability. -/
theorem crossing_probability_of_finite_horizons
    (μ : Measure (ℕ → ℝ)) (η a β : ℝ) (e : ℝ≥0∞)
    (hf : ∀ N : ℕ, μ {xs | oneStreamTime η a β xs ≤ (N : ℕ∞)} ≤ e) :
    μ {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} ≤ e := by
  let A (N : ℕ) : Set (ℕ → ℝ) := {xs | ∃ n ≤ N, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  have hm : Monotone A := fun _ _ hab _ ⟨n,hn,h⟩ => ⟨n,hn.trans hab,h⟩
  have he : {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} =
      ⋃ N, A N := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨n,hn⟩ => ⟨n,n,le_rfl,hn⟩, fun ⟨N,n,hn,h⟩ => ⟨n,h⟩⟩
  rw [he, hm.measure_iUnion]
  apply iSup_le
  intro N
  refine (measure_mono ?_).trans (hf N)
  rintro x ⟨n,hn,h⟩
  change oneStreamTime η a β x ≤ (N : ℕ∞)
  unfold oneStreamTime
  exact iInf_le_of_le n (iInf_le_of_le h (by exact_mod_cast hn))

/-- The null half of the two-phase guarantee, with the exact numerical
probability inputs supplied by the already proved single-stage bounds. -/
theorem twoPhase_null_of_paper_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (j : ι) (hj : j ∈ Z) (hord : j ∈ ord) (hnd : ord.Nodup) (P : Instance ι)
    (hδ : 0 < δ)
    [IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w))]
    (hs : ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hc : ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ)))) :
    let T := twoPhase d γ δ Z r w ord
    (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} ≤ ENNReal.ofReal δ := by
  intro T
  let E := ENNReal.ofReal (Real.exp (-Real.log (2/δ)))
  have ha := twoPhase_null_bound_of_single_stage_bounds d γ δ Z r w ord j hj hord hnd
    P.law (Measure.infinitePi (fun _ : ℕ => drawLaw w)) E E
  have hca := crossing_probability_of_finite_horizons _ (γ-r) r (Real.log (2/δ)) E hc
  have H := ha (by
    refine (measure_mono ?_).trans hs
    rintro p ⟨t,ht,he⟩
    rw [screen_history_eq_stat d γ δ Z r w ord p.1 p.2 j t ht] at he
    exact (EReal.coe_le_coe_iff.2 he).trans (le_iSup (fun t =>
      (screenStat d γ r j p.1 p.2 t : EReal)) t)) hca
  have hex : Real.exp (-Real.log (2/δ)) = δ / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    simp [div_eq_mul_inv, mul_comm]
  have hE : E+E = ENNReal.ofReal δ := by
    unfold E
    rw [hex, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hE] at H
  have hsub : {p : T.Ξ × Tape ι | T.Accepts p.1 p.2} ⊆
      {p : T.Ξ × Tape ι | ∃ n : ℕ, T.accept p.1 (T.hist p.1 p.2 n) = true} := by
    rintro p ⟨n,hn,ha'⟩
    exact ⟨n,ha'⟩
  exact (measure_mono hsub).trans H

end MetricMinTest.Supplement
end

/- ExactNullMetricCover -/
section
open scoped BigOperators ENNReal
open MeasureTheory

namespace MetricMinTest.Supplement

theorem drawLaw_probability {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) : IsProbabilityMeasure (drawLaw w) := by
  classical
  apply isProbabilityMeasure_iff.2
  unfold drawLaw
  let f (i : ι) := ENNReal.ofReal (w i / ∑ j, w j) • Measure.dirac i
  have he (s : Finset ι) : (∑ i ∈ s, f i) Set.univ = ∑ i ∈ s, f i Set.univ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [Finset.sum_insert hi, Measure.add_apply, ih]
  change (∑ i, f i) Set.univ = 1
  rw [he]
  simp only [f, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hw i) hW.le),
    ← Finset.sum_div, div_self hW.ne', ENNReal.ofReal_one]

theorem workload_allocation_positive {ι : Type} [Fintype ι] (w a : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hf : 1 ≤ ∑ j, w j * a j) : 0 < ∑ j, w j := by
  classical
  by_contra hW
  have hz : ∀ j, w j = 0 := by
    intro j
    have hle : w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
    exact le_antisymm (hle.trans (le_of_not_gt hW)) (hw j)
  simp [hz] at hf
  linarith

theorem violating_cover_bad_center {ι : Type} (P : Instance ι) (d : ι → ι → ℝ)
    (Z : Finset ι) (r : ℝ) (hC : IsRCover d Z r) (hP : InClass d P)
    (hbad : IsViolating P) : ∃ j ∈ Z, P.mean j < r := by
  obtain ⟨i,hi⟩ := hbad
  obtain ⟨j,hj,hij⟩ := hC.2 i
  have h := (neg_abs_le (P.mean i - P.mean j)).trans' (neg_le_neg ((hP i j).trans hij))
  exact ⟨j,hj,by linarith⟩

end MetricMinTest.Supplement
end

/- ExactStoppingTimeMeasurable -/
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

theorem measurable_stopTime_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q}) :
    Measurable (fun p : T.Ξ × Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  classical
  simp only [Tester.stopTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  let Ω := T.Ξ × Tape ι
  have he : (fun p : Ω => ⨅ (_ : T.next p.1 (T.hist p.1 p.2 n) = none),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun p : Ω => if T.next p.1 (T.hist p.1 p.2 n) = none then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext p
    by_cases h : T.next p.1 (T.hist p.1 p.2 n) = none <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  exact hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = none)
    (fun qs => hnext qs none) n

theorem twoPhase_stopTime_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    Measurable (fun p : T.Ξ × Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  intro T
  exact measurable_stopTime_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)

end MetricMinTest.Supplement
end

/- ExactNullFinishedBridge -/
section
open MeasureTheory
open scoped BigOperators ENNReal

namespace MetricMinTest.Supplement

/-- For a violating instance, the accepted single-stage bounds, applied to the
bad cover centre, suffice for the exact tester's false-acceptance guarantee. -/
theorem twoPhase_null_for_violating {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (P : Instance ι) (hP : InClass d P)
    (hδ : 0 < δ) (hC : IsRCover d Z r) (hbad : IsViolating P)
    (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hB : ∀ j ∈ Z, P.mean j < r →
      ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA : ∀ j ∈ Z, P.mean j < r → ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ)))) :
    let T := twoPhase d γ δ Z r w ord
    (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} ≤ ENNReal.ofReal δ := by
  obtain ⟨j,hj,hjr⟩ := violating_cover_bad_center P d Z r hC hP hbad
  have hW : 0 < ∑ i,w i := workload_allocation_positive w _ hw (hf j hj)
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  exact twoPhase_null_of_paper_bounds d γ δ Z r w ord j hj (hord j) hnd P hδ
    (hB j hj hjr) (hA j hj hjr)

end MetricMinTest.Supplement
end

/- ExactCleanupCostConstants -/
section
namespace MetricMinTest.Supplement

/-- The ceiling on screening time and mean clean-up time still fit into the
paper's exact cost constants. L'=log(2/δ), L=log(1/δ); rho need not be rounded. -/
theorem screening_cleanup_cost_constants
    (H η L L' logρ : ℝ) (hH : 0 < H) (hη : η ∈ Set.Ioc (0 : ℝ) (1/4))
    (hHη : 1 ≤ H * η^2) (hL : 2 * Real.log 2 ≤ L)
    (hL' : L' = L + Real.log 2) :
    (8*L'+16*logρ)*H + 1 + 2*(L'+η)*H ≤ H*(15*L+16*logρ+1) := by
  have hηsq : η^2 ≤ 1/16 := by
    have hh := mul_le_mul hη.2 hη.2 hη.1.le (by norm_num : (0 : ℝ) ≤ 1/4)
    nlinarith
  have hH16 : 16 ≤ H := by
    have hh := mul_le_mul_of_nonneg_left hηsq hH.le
    linarith
  have hclean : 2*η*H + 1 ≤ H := by
    have hh := mul_le_mul_of_nonneg_right hη.2 hH.le
    nlinarith
  have hlog : 10*L' ≤ 15*L := by rw [hL']; linarith
  have hlog' := mul_le_mul_of_nonneg_right hlog hH.le
  nlinarith

end MetricMinTest.Supplement
end

/- ExactScreeningReplay -/
section
namespace MetricMinTest.Supplement

/-- On every recorded screening step, the chosen label is the next private draw;
the value is the next unused observation of that label. -/
theorem twoPhase_screening_replay {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (ξ : (twoPhase d γ δ Z r w ord).Ξ) (ω : ι → ℕ → ℝ) (N k : ℕ)
    (hk : k < ((twoPhase d γ δ Z r w ord).hist ξ ω N).length)
    (hs : k < ⌈(8 * Real.log (2 / δ) + 16 * Real.log (regionRatio d γ Z r)) *
      regionWorkload d γ Z r⌉₊) :
    let T := twoPhase d γ δ Z r w ord
    let h := T.hist ξ ω N
    h[k] = (ξ k, ω (ξ k) ((h.take k).countP (fun p => decide (p.1 = ξ k)))) := by
  intro T h
  have hreplay := hist_replay_label T ξ ω N k hk
  dsimp only at hreplay
  have htake : (h.take k).length = k := by rw [List.length_take, min_eq_left hk.le]
  have hnext : T.next ξ (h.take k) = some (ξ k) := by
    change (twoPhase d γ δ Z r w ord).next ξ (h.take k) = _
    unfold twoPhase
    dsimp only
    rw [htake, if_pos hs]
  rw [hnext] at hreplay
  have hj : h[k].1 = ξ k := (Option.some.inj hreplay).symm
  have hsnd := hist_coordinate T ξ ω N k hk
  change h[k].2 = ω h[k].1 ((h.take k).countP (fun p => decide (p.1 = h[k].1))) at hsnd
  rw [hj] at hsnd
  exact Prod.ext hj hsnd

end MetricMinTest.Supplement
end

/- ExactStreamAcceptance -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- Each accepted target either crossed in screening or crossed on the original
observation stream after skipping precisely its observations already consumed. -/
theorem twoPhase_accept_forces_stream_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (z : ι) (hz : z ∈ Z) (hord : z ∈ ord)
    (hacc : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = true) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (∃ t ≤ T1, L' ≤ stat z (h.take T1) t) ∨
    (∃ k n : ℕ, 1 ≤ n ∧ T1+k+n ≤ h.length ∧
      L' ≤ oneStreamStat (γ-r) r
        (fun t => ω z (((h.take (T1+k)).countP (fun p => decide (p.1 = z))) + t)) n) := by
  intro h L' T1 stat survivors tests
  rcases twoPhase_accept_forces_labelled_crossing d γ δ Z r w ord ξ ω N z hz hord hacc with hs | hc
  · exact Or.inl hs
  · right
    obtain ⟨q,hq,hqz,k,n,hn,hN,hkn,he,hlabels⟩ := hc
    change q ∈ tests (h.take T1) at hq
    obtain ⟨qz,hmem,hqeq⟩ := List.mem_map.mp hq
    subst q
    change qz = z at hqz
    subst qz
    change L' ≤ oneStreamStat (γ-r) r
      (fun t => (((h.drop T1).map Prod.snd).drop k).getD t 0) n at he
    change k+n ≤ ((h.drop T1).map Prod.snd).length at hkn
    have hl : T1+k+n ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    refine ⟨k,n,hn,hl,?_⟩
    rw [← List.map_drop, List.drop_drop] at he
    have heq := oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N z (T1+k) n
      (γ-r) r hl hlabels
    exact heq ▸ he

end MetricMinTest.Supplement
end

/- ExactSurvivorBound -/
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- The exponential moment from B.1 bounds the probability that a particular
centre survives the screening pass by 1/rho. -/
theorem screen_survival_of_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → ℝ) (hm : Measurable S) (L H ρ : ℝ) (hH : 0 < H) (hρ : 0 < ρ)
    (t : ℕ) (ht : (8*L + 16*Real.log ρ)*H ≤ (t : ℝ))
    (hf : ∫⁻ p, ENNReal.ofReal (Real.exp (-(S p)/2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(t : ℝ)/(16*H)))) :
    μ {p | S p < L} ≤ ENNReal.ofReal ρ⁻¹ := by
  let f (p : Ω) := ENNReal.ofReal (Real.exp (-(S p)/2))
  let a := ENNReal.ofReal (Real.exp (-L/2))
  have hm' : Measurable f := by unfold f; fun_prop
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {p | S p < L} ⊆ {p | a ≤ f p} := by
    intro p hp
    change S p < L at hp
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  calc
    _ ≤ μ {p | a ≤ f p} := measure_mono hsub
    _ ≤ (∫⁻ p, f p ∂μ) / a := meas_ge_le_lintegral_div hm'.aemeasurable ha hatop
    _ ≤ ENNReal.ofReal (Real.exp (-(t : ℝ)/(16*H))) / a := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' hf le_rfl
    _ ≤ _ := by
      dsimp only [a]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      apply ENNReal.ofReal_le_ofReal
      have hr : Real.exp (-Real.log ρ) = ρ⁻¹ := by rw [Real.exp_neg, Real.exp_log hρ]
      rw [← hr, Real.exp_le_exp]
      have hh : L/2+Real.log ρ ≤ (t : ℝ)/(16*H) :=
        (le_div_iff₀ (by positivity)).2 (by nlinarith)
      simp only [neg_div]
      linarith

open Classical in
/-- Linearity of expectation needs no independence between centres that survive
the same screening observations. -/
theorem expected_survivor_count {Ω ι : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Finset ι) (G : ι → Set Ω) (q : ℝ≥0∞)
    (hm : ∀ i ∈ Z, MeasurableSet (G i)) (hp : ∀ i ∈ Z, μ (G i) ≤ q) :
    (∫⁻ x, ((Z.filter (fun i => x ∈ G i)).card : ℝ≥0∞) ∂μ) ≤ (Z.card : ℝ≥0∞)*q := by
  classical
  have he (x : Ω) : ((Z.filter (fun i => x ∈ G i)).card : ℝ≥0∞) =
      ∑ i ∈ Z, (G i).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    simp only [Set.indicator]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [he]
  rw [lintegral_finsetSum Z (fun i hi => measurable_const.indicator (hm i hi))]
  calc
    _ = ∑ i ∈ Z, μ (G i) := Finset.sum_congr rfl (fun i hi => lintegral_indicator_one (hm i hi))
    _ ≤ ∑ _i ∈ Z, q := Finset.sum_le_sum hp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end MetricMinTest.Supplement
end

/- ExactSurvivorWorkload -/
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- Under the screening bound, the expected number needing individual
cleanup is at most the workload times the squared threshold gap. -/
theorem expected_survivors_le_workload {Ω ι : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Finset ι) (G : ι → Set Ω)
    (H η : ℝ) (hH : 0 < H) (hη : 0 < η) (hZ : Z.Nonempty)
    (hm : ∀ i ∈ Z, MeasurableSet (G i))
    (hp : ∀ i ∈ Z, μ (G i) ≤ ENNReal.ofReal ((Z.card : ℝ) * (η^2)⁻¹ / H)⁻¹) :
    (∫⁻ x, ((Z.filter (fun i => x ∈ G i)).card : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (H*η^2) := by
  classical
  let ρ := (Z.card : ℝ) * (η^2)⁻¹ / H
  have hc : 0 < (Z.card : ℝ) := by exact_mod_cast hZ.card_pos
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hreal : (Z.card : ℝ) * ρ⁻¹ = H * η^2 := by
    unfold ρ
    field_simp
  calc
    _ ≤ (Z.card : ℝ≥0∞) * ENNReal.ofReal ρ⁻¹ :=
      expected_survivor_count μ Z G _ hm hp
    _ = _ := by
      conv_lhs => lhs; rw [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul hc.le, hreal]

end MetricMinTest.Supplement
end

/- ExactCleanupCap -/
section
namespace MetricMinTest.Supplement

/-- The selected cleanup cap makes the individual false-rejection allowance
δ/(2M), where M is the number of survivors chosen by the screening phase. -/
theorem cleanup_cap_meets_single_stream_bound (δ η : ℝ) (M : ℕ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hη : 0 < η) (hM : 0 < M) :
    let β := Real.log (2 / δ)
    let ε := δ / (2 * (M : ℝ))
    let N : ℕ := ⌈32 * (η^2)⁻¹ * (β + Real.log (M : ℝ))⌉₊
    0 < ε ∧ max (4*β) (32*Real.log (1/ε)) ≤ (N : ℝ)*η^2 := by
  intro β ε N
  have hδpos : 0 < δ := hδ.1
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hm1 : 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hM.ne')
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hβ : 0 ≤ β := Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hlog : Real.log (1/ε) = β + Real.log (M : ℝ) := by
    have he : 1 / ε = (2/δ)*(M : ℝ) := by dsimp [ε]; field_simp
    rw [he, Real.log_mul (by positivity) hm.ne']
  have hη2 : 0 < η^2 := by positivity
  have hcap : 32 * (η^2)⁻¹ * (β+Real.log (M : ℝ)) ≤ (N : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hcap hη2.le
  have he : 32 * (η^2)⁻¹ * (β+Real.log (M : ℝ)) * η^2 =
      32*(β+Real.log (M : ℝ)) := by field_simp
  rw [he] at hmul
  refine ⟨hε, max_le ?_ ?_⟩
  · have hlogM := Real.log_nonneg hm1
    linarith
  · rw [hlog]
    exact hmul

end MetricMinTest.Supplement
end

/- ExactRejectionInterval -/
section
namespace MetricMinTest.Supplement

theorem firstCrossing_none_take (a η β : ℝ) (N : ℕ) (xs : List ℝ) (k : ℕ)
    (h : firstCrossing a η β N xs = none) :
    firstCrossing a η β N (xs.take k) = none := by
  classical
  unfold firstCrossing at h ⊢
  rw [List.find?_eq_none] at h ⊢
  intro t ht hb
  have hp : t ≤ (xs.take k).length ∧
      β ≤ oneStreamStat η a (fun s => (xs.take k).getD s 0) t := of_decide_eq_true hb
  have ht' : t ≤ k ∧ t ≤ xs.length := by simpa only [List.length_take, le_min_iff] using hp.1
  apply h t ht
  exact decide_eq_true ⟨ht'.2, (oneStreamStat_take xs k t ht'.1) ▸ hp.2⟩

/-- A terminal rejection comes from a real test that ran to its sample cap
without crossing; all the queries in that interval have that test's label. -/
theorem seqStatus_reject_has_exhausted_interval {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr false) :
    ∃ q ∈ tests, ∃ k : ℕ, k + q.2.2.2.2 ≤ xs.length ∧
      firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (xs.drop k) = none ∧
      ∀ t, t < q.2.2.2.2 → seqStatus tests (xs.take (k+t)) = Sum.inl q.1 := by
  classical
  induction tests generalizing xs with
  | nil => cases h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      by_cases hN : N ≤ xs.length
      · refine ⟨(j,a,η,β,N), List.mem_cons_self, 0, by simpa, by simpa, ?_⟩
        intro t ht
        change t < N at ht
        rw [Nat.zero_add]
        exact seqStatus_cons_pending j a η β N qs _
          (firstCrossing_none_take a η β N xs t hf) (by simp; omega)
      · rw [if_neg hN] at h
        cases h
    | some m =>
      have hb := List.find?_some hf
      have hm : m ≤ xs.length := (of_decide_eq_true hb :
        m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m).1
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      obtain ⟨q,hq,k,hN,hcross,hactive⟩ := ih (xs.drop m) h
      refine ⟨q,List.mem_cons_of_mem _ hq,m+k,?_,?_,?_⟩
      · simp only [List.length_drop] at hN
        omega
      · simpa only [List.drop_drop, Nat.add_comm] using hcross
      · intro t ht
        have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
        rw [if_pos (by omega)] at hsome
        rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
        have he : m+k+t-m = k+t := by omega
        rw [he]
        exact hactive t ht

/-- A rejected capped test falls inside the exact A.1 positive-case failure event. -/
theorem firstCrossing_none_cap_lt_time (a η β : ℝ) (N : ℕ) (xs : List ℝ)
    (hlen : N ≤ xs.length) (h : firstCrossing a η β N xs = none) :
    (N : ℕ∞) < oneStreamTime η a β (fun t => xs.getD t 0) := by
  classical
  unfold firstCrossing at h
  have hn := List.find?_eq_none.mp h
  have hb : ((N+1 : ℕ) : ℕ∞) ≤ oneStreamTime η a β (fun t => xs.getD t 0) := by
    unfold oneStreamTime
    refine le_iInf (fun n => le_iInf (fun hn' => ?_))
    have hlt : N < n := by
      by_contra ht
      have hNn : n ≤ N := Nat.le_of_not_gt ht
      have hmem : n ∈ List.range' 1 N := List.mem_range'_1.mpr ⟨hn'.1, by omega⟩
      exact hn n hmem (decide_eq_true ⟨hNn.trans hlen,hn'.2⟩)
    exact_mod_cast hlt
  exact (by exact_mod_cast Nat.lt_succ_self N : (N : ℕ∞) < ((N+1 : ℕ) : ℕ∞)).trans_le hb

end MetricMinTest.Supplement
end

/- ExactFirstRejection -/
section
namespace MetricMinTest.Supplement

/-- A terminal rejection comes from a real test that ran to its sample cap
without crossing; all the queries in that interval have that test's label. -/
theorem seqStatus_reject_has_first_exhausted_interval {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr false) (hnd : (tests.map Prod.fst).Nodup) :
    ∃ q ∈ tests, ∃ k : ℕ, k + q.2.2.2.2 ≤ xs.length ∧
      firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (xs.drop k) = none ∧
      (∀ t, t < q.2.2.2.2 → seqStatus tests (xs.take (k+t)) = Sum.inl q.1) ∧
      (∀ t, t < k → seqStatus tests (xs.take t) ≠ Sum.inl q.1) := by
  classical
  induction tests generalizing xs with
  | nil => cases h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr false at h
      by_cases hN : N ≤ xs.length
      · refine ⟨(j,a,η,β,N), List.mem_cons_self, 0, by simpa, by simpa, ?_, fun t ht => by omega⟩
        intro t ht
        change t < N at ht
        rw [Nat.zero_add]
        exact seqStatus_cons_pending j a η β N qs _
          (firstCrossing_none_take a η β N xs t hf) (by simp; omega)
      · rw [if_neg hN] at h
        cases h
    | some m =>
      have hb := List.find?_some hf
      have hm : m ≤ xs.length := (of_decide_eq_true hb :
        m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m).1
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      have hnd' : j ∉ qs.map Prod.fst ∧ (qs.map Prod.fst).Nodup := by simpa using hnd
      obtain ⟨q,hq,k,hN,hcross,hactive,hfirst⟩ := ih (xs.drop m) h hnd'.2
      have hne : j ≠ q.1 := fun hh => hnd'.1 (hh ▸ List.mem_map.mpr ⟨q,hq,rfl⟩)
      have hmN : m ≤ N := by
        have hr := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
        omega
      refine ⟨q,List.mem_cons_of_mem _ hq,m+k,?_,?_,?_,?_⟩
      · simp only [List.length_drop] at hN
        omega
      · simpa only [List.drop_drop, Nat.add_comm] using hcross
      · intro t ht
        have hsome := firstCrossing_take a η β N xs m (m+k+t) hf
        rw [if_pos (by omega)] at hsome
        rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
        have he : m+k+t-m = k+t := by omega
        rw [he]
        exact hactive t ht


      · intro t ht
        by_cases htm : t < m
        · have hnone := firstCrossing_take a η β N xs m t hf
          rw [if_neg (Nat.not_le.mpr htm)] at hnone
          rw [seqStatus_cons_pending j a η β N qs _ hnone (by simp; omega)]
          exact fun he => hne (Sum.inl.inj he)
        · have hsome := firstCrossing_take a η β N xs m t hf
          rw [if_pos (by omega)] at hsome
          rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
          exact hfirst (t-m) (by omega)

end MetricMinTest.Supplement
end

/- ExactGatedRejection -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- A terminal negative answer identifies an actual capped cleanup test, and
its first query is determined before reading the unused part of its stream. -/
theorem twoPhase_reject_forces_gated_exhaustion {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none)
    (hreject : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = false) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  T1 ≤ h.length ∧
  ∃ q ∈ tests (h.take T1), ∃ k : ℕ,
    0 < q.2.2.2.2 ∧ k+q.2.2.2.2 ≤ ((h.drop T1).map Prod.snd).length ∧
    firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      (((h.drop T1).map Prod.snd).drop k) = none ∧
    (∀ t, t < q.2.2.2.2 → ∀ ht : T1+k+t < h.length, h[T1+k+t].1 = q.1) ∧
    cleanupGate (twoPhase d γ δ Z r w ord) ξ ω q.1 T1
      (streamCount q.1 (h.take (T1+k))) := by
  intro h L' T1 stat survivors tests
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = none at hstop
  change (if h.length < T1 then false else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim (fun _ => false) id)
    = false at hreject
  have hh : ¬ h.length < T1 := by
    intro ht
    rw [if_pos ht] at hstop
    cases hstop
  rw [if_neg hh] at hstop hreject
  have hrun : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr false := by
    cases he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl j => rw [he] at hstop; cases hstop
    | inr b => exact congrArg Sum.inr (by simpa only [he, Sum.elim_inr, id_eq] using hreject)
  have htestnd : ((tests (h.take T1)).map Prod.fst).Nodup := by
    change ((survivors (h.take T1)).map _).map Prod.fst |>.Nodup
    rw [List.map_map]
    change ((survivors (h.take T1)).map id).Nodup
    rw [List.map_id]
    exact hnd.filter _
  obtain ⟨q,hq,k,hkn,hcross,hactive,hfirst⟩ :=
    seqStatus_reject_has_first_exhausted_interval _ _ hrun htestnd
  have hcap : 0 < q.2.2.2.2 := by
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hq
    subst q
    change 0 < ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
    apply Nat.ceil_pos.mpr
    have hL : 0 < L' := Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
    have hLen : 1 ≤ ((survivors (h.take T1)).length : ℝ) := by
      exact_mod_cast List.length_pos_of_mem hz
    have hln := Real.log_nonneg hLen
    have hη : 0 < γ-r := sub_pos.mpr hγ
    positivity
  refine ⟨by omega,q,hq,k,hcap,hkn,hcross,?_,?_⟩
  · intro t ht hv
    have hreplay := hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
    change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
    change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
      else (seqStatus (tests ((h.take (T1+k+t)).take T1))
        (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
    have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
    rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
      List.drop_take, List.map_take] at hreplay
    have he : T1+k+t-T1 = k+t := by omega
    rw [he, hactive t ht] at hreplay
    exact (Option.some.inj hreplay).symm

  · have hk : T1+k ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    have hnext (u : ℕ) (hu : T1+u ≤ h.length) :
        (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω (T1+u)) =
        (seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u)).elim some (fun _ => none) := by
      rw [← hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+u) hu]
      change (if (h.take (T1+u)).length < T1 then some (ξ (h.take (T1+u)).length)
        else (seqStatus (tests ((h.take (T1+u)).take T1))
          (((h.take (T1+u)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _
      have hr : ¬ (h.take (T1+u)).length < T1 := by rw [List.length_take]; omega
      rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+u),
        List.drop_take, List.map_take, Nat.add_sub_cancel_left]
    refine ⟨T1+k, by omega, ?_, ?_, ?_⟩
    · rw [hnext k hk]
      have hc := hactive 0 hcap
      simp only [Nat.add_zero] at hc
      rw [hc]
      rfl
    · rw [hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+k) hk]
    · intro v hv hlt hbad
      let u := v-T1
      have he : T1+u = v := by dsimp [u]; omega
      rw [← he, hnext u (by omega)] at hbad
      apply hfirst u (by omega)
      cases hx : seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u) with
      | inl i =>
        rw [hx] at hbad
        exact congrArg Sum.inl (Option.some.inj hbad)
      | inr b => rw [hx] at hbad; cases hbad

end MetricMinTest.Supplement
end

/- ExactStreamRejection -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- Each real terminal negative answer identifies a failing original stream
suffix and retains exactly the survivor count used to select its cap. -/
theorem twoPhase_reject_subset_of_counted_stream_failures {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none)
    (hreject : (twoPhase d γ δ Z r w ord).accept ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = false) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  let M := (survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1)).length
  let cap : ℕ := ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log (M : ℝ))⌉₊
  ∃ z ∈ survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1), ∃ m : ℕ,
    cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 m ∧
    (cap : ℕ∞) < oneStreamTime (γ-r) r L' (fun t => ω z (m+t)) := by
  intro h L' T1 stat survivors tests M cap
  obtain ⟨hT,q,hq,k,hcap,hkn,hcross,hlabels,hgate⟩ :=
    twoPhase_reject_forces_gated_exhaustion d γ δ Z r w ord ξ ω N hnd hγ hδ hstop hreject
  change q ∈ tests (h.take T1) at hq
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hq
  subst q
  have hh : h.take T1 = (twoPhase d γ δ Z r w ord).hist ξ ω T1 :=
    hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N T1 hT
  have hz' : z ∈ survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1) := by
    rwa [← hh]
  let m := streamCount z (h.take (T1+k))
  refine ⟨z,hz',m,hgate,?_⟩
  let B := ((h.drop (T1+k)).map Prod.snd)
  have hlen : T1+k+cap ≤ h.length := by
    change T1 ≤ h.length at hT
    change k+⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
      ≤ ((h.drop T1).map Prod.snd).length at hkn
    rw [hh] at hkn
    change k+cap ≤ ((h.drop T1).map Prod.snd).length at hkn
    simp only [List.length_map, List.length_drop] at hkn
    omega
  have hcross' : firstCrossing r (γ-r) L' cap B = none := by
    change firstCrossing r (γ-r) L'
      ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
      (((h.drop T1).map Prod.snd).drop k) = none at hcross
    rw [hh, ← List.map_drop, List.drop_drop] at hcross
    simpa only [B, Nat.add_comm] using hcross
  have hb : ((cap+1 : ℕ) : ℕ∞) ≤ oneStreamTime (γ-r) r L' (fun t => ω z (m+t)) := by
    unfold oneStreamTime
    refine le_iInf (fun n => le_iInf (fun hn => ?_))
    have hn' : cap < n := by
      by_contra ht
      have hncap : n ≤ cap := Nat.le_of_not_gt ht
      have hB : n ≤ B.length := by simp only [B,List.length_map,List.length_drop]; omega
      have hlab (t : ℕ) (htn : t < n) (hv : T1+k+t < h.length) :
          h[T1+k+t].1 = z := by
        apply hlabels t _ hv
        change t < ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
        rw [hh]
        exact htn.trans_le hncap
      have heq := oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N z
        (T1+k) n (γ-r) r (by change T1+k+n ≤ h.length; omega) hlab
      change oneStreamStat (γ-r) r (fun t => B.getD t 0) n =
        oneStreamStat (γ-r) r (fun t => ω z (m+t)) n at heq
      have hmem : n ∈ List.range' 1 cap := List.mem_range'_1.mpr ⟨hn.1,by omega⟩
      unfold firstCrossing at hcross'
      exact List.find?_eq_none.mp hcross' n hmem
        (decide_eq_true ⟨hB, heq ▸ hn.2⟩)
    exact_mod_cast hn'
  exact (by exact_mod_cast Nat.lt_succ_self cap : (cap : ℕ∞) < ((cap+1 : ℕ) : ℕ∞)).trans_le hb

end MetricMinTest.Supplement
end

/- ExactCountedGate -/
section
namespace MetricMinTest

/-- Refine the first-cleanup gate by any statistic of the screening history.
The refinement still cannot depend on the unused coordinates of that stream. -/
theorem cleanupGate_counted_congr_mask {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (ω ω' : ι → ℕ → ℝ) (j : ι) (start m M : ℕ)
    (F : List (ι × ℝ) → ℕ)
    (hagree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c) :
    (cleanupGate T ξ ω j start m ∧ F (T.hist ξ ω start) = M) ↔
      (cleanupGate T ξ ω' j start m ∧ F (T.hist ξ ω' start) = M) := by
  have move (v v' : ι → ℕ → ℝ)
      (ha : ∀ i c, i ≠ j ∨ c < m → v i c = v' i c)
      (h : cleanupGate T ξ v j start m ∧ F (T.hist ξ v start) = M) :
      cleanupGate T ξ v' j start m ∧ F (T.hist ξ v' start) = M := by
    refine ⟨(cleanupGate_congr_mask T ξ v v' j start m ha).mp h.1, ?_⟩
    obtain ⟨n,hs,_,hc,_⟩ := h.1
    have hh : T.hist ξ v start = T.hist ξ v' start := by
      apply hist_eq_of_masked_stream T ξ v v' j m start ha
      change streamCount j (T.hist ξ v start) ≤ m
      rw [← hc]
      exact hist_streamCount_mono T ξ v j hs
    rw [← hh]
    exact h.2
  exact ⟨move ω ω' hagree, move ω' ω (fun i c hc => (hagree i c hc).symm)⟩

end MetricMinTest
end

/- ExactCountedIndependence -/
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

/-- Adding the observed screening count to the gate does not change the law
of its unused stream suffix. The event may be any measurable suffix event. -/
theorem countedGate_independent_suffix_event {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (μ : Measure (Tape ι))
    (hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ)
    (j : ι) (start m M : ℕ) (F : List (ι × ℝ) → ℕ)
    (E : Set (ℕ → ℝ)) (hE : MeasurableSet E)
    (hG : MeasurableSet {ω : Tape ι | cleanupGate T ξ ω j start m ∧ F (T.hist ξ ω start) = M}) :
    let G : Set (Tape ι) := {ω | cleanupGate T ξ ω j start m ∧ F (T.hist ξ ω start) = M}
    let C : Set (Tape ι) := {ω | (fun t => ω j (m+t)) ∈ E}
    μ (G ∩ C) = μ G * μ C := by
  classical
  intro G C
  let R : Set (ι × ℕ) := {i | i.1 = j ∧ m ≤ i.2}
  let S := Rᶜ
  let fill (v : S → ℝ) (i : ι) (k : ℕ) := if h : (i,k) ∈ S then v ⟨(i,k),h⟩ else 0
  let suffix (v : R → ℝ) (t : ℕ) := v ⟨(j,m+t),rfl,Nat.le_add_right _ _⟩
  let A : Set (S → ℝ) := fill ⁻¹' G
  let B : Set (R → ℝ) := suffix ⁻¹' E
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    by_cases h : (i,k) ∈ S
    · simpa only [fill, dif_pos h] using (measurable_pi_apply (⟨(i,k),h⟩ : S))
    · simp [fill,h]
  have hsuffix : Measurable suffix := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have heG : G = (fun (ω : Tape ι) (i : S) => ω i.1.1 i.1.2) ⁻¹' A := by
    ext ω
    apply cleanupGate_counted_congr_mask T ξ ω _ j start m M F
    intro i c hi
    have hh : (i,c) ∈ S := by
      change ¬ (i = j ∧ m ≤ c)
      rintro ⟨he,hmc⟩
      rcases hi with hn | hl
      · exact hn he
      · omega
    simp [fill, hh]
  have heC : C = (fun (ω : Tape ι) (i : R) => ω i.1.1 i.1.2) ⁻¹' B := rfl
  rw [heG,heC]
  exact coordinate_blocks_event_product μ (fun (p : ι × ℕ) (ω : Tape ι) => ω p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hind
    S R disjoint_compl_left A B (hfill hG) (hsuffix hE)

end MetricMinTest.Supplement
end

/- ExactCleanupWeights -/
section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- Each queried survivor can spend only its share of the total cleanup
error budget, regardless of earlier outcomes and which queries are skipped. -/
theorem sum_survivor_error_shares_le_one {ι : Type} (S : Finset ι) (active : ι → Prop) :
    (∑ z ∈ S, if active z then (S.card : ℝ≥0∞)⁻¹ else 0) ≤ 1 := by
  classical
  by_cases hem : S = ∅
  · simp [hem]
  have hc : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
  have hc' : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  calc
    _ ≤ ∑ _z ∈ S, (S.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_le_sum
      intro z _
      split <;> simp
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hc' (by simp)]

end MetricMinTest.Supplement
end

/- ExactCountedMeasurable -/
section
namespace MetricMinTest.Supplement

open Classical in
theorem twoPhase_counted_gate_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (j : ι) (m M : ℕ) :
  let T := twoPhase d γ δ Z r w ord
  let T1 : ℕ := ⌈(8 * Real.log (2 / δ) + 16 * Real.log (regionRatio d γ Z r)) *
    regionWorkload d γ Z r⌉₊
  let F : List (ι × ℝ) → ℕ := fun h =>
    (ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1,
      (((h.take T1).take t).map (fun p =>
        max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
        (max (γ - r - d z p.1) 0)^2 / 2)).sum < Real.log (2 / δ)))).length
  MeasurableSet {p : T.Ξ × Tape ι |
    cleanupGate T p.1 p.2 j T1 m ∧ F (T.hist p.1 p.2 T1) = M} := by
  intro T Tstart F
  apply (twoPhase_cleanupGate_measurable d γ δ Z r w ord j Tstart m).inter
  apply hist_event_measurable_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)
    (fun _ _ h => F h = M) _ Tstart
  intro qs
  let Ω := (ℕ → ι) × Tape ι
  let h (p : Ω) := fixedHistory p.2 qs
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let score (z j : ι) (x : ℝ) :=
    max (γ - r - d z j) 0 * (x - r - d z j) - (max (γ - r - d z j) 0)^2 / 2
  let stat (z : ι) (h : List (ι × ℝ)) (t : ℕ) :=
    ((h.take t).map (fun p => score z p.1 p.2)).sum
  let pass (p : Ω) (z : ι) := decide (z ∈ Z ∧ ∀ t ≤ T1, stat z ((h p).take T1) t < L')
  let survivors (p : Ω) := ord.filter (pass p)
  have ht (z : ι) : MeasurableSet {p : Ω | pass p z = true} := by
    have he : {p : Ω | pass p z = true} =
        {_p : Ω | z ∈ Z} ∩ (⋂ t : ℕ, {p : Ω |
          t ≤ T1 → stat z ((h p).take T1) t < L'}) := by
      ext p
      simp [pass]
    rw [he]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter (fun t => ?_))
    by_cases hT : t ≤ T1
    · have hM : Measurable (fun p : Ω => stat z ((h p).take T1) t) := by
        change Measurable (fun p : Ω => ((((h p).take T1).take t).map
          (fun p => score z p.1 p.2)).sum)
        simp only [List.take_take]
        exact fixedHistory_score_measurable Prod.snd measurable_snd qs (min t T1) (score z)
          (fun j => by unfold score; fun_prop)
      simpa only [hT, true_implies] using measurableSet_lt hM measurable_const
    · simp [hT]
  change MeasurableSet {p : Ω | (survivors p).length = M}
  exact fibre_measurable_comp survivors List.length
    (filter_fibre_measurable ord pass ht) M

end MetricMinTest.Supplement
end

/- ExactSuffixFailure -/
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

/-- Not reaching the threshold by a finite cap is a measurable suffix event. -/
theorem stream_failure_measurable (η a β : ℝ) (N : ℕ) :
    MeasurableSet {xs : ℕ → ℝ | (N : ℕ∞) < oneStreamTime η a β xs} := by
  classical
  have he : {xs : ℕ → ℝ | (N : ℕ∞) < oneStreamTime η a β xs} =
      (⋃ n : ℕ, {xs : ℕ → ℝ | n ≤ N ∧ 1 ≤ n ∧ β ≤ oneStreamStat η a xs n})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · rintro h ⟨n,hn,hn1,hβ⟩
      have hb : oneStreamTime η a β x ≤ (N : ℕ∞) := by
        unfold oneStreamTime
        exact iInf_le_of_le n (iInf_le_of_le ⟨hn1,hβ⟩ (by exact_mod_cast hn))
      exact (not_lt_of_ge hb) h
    · intro h
      have hb : ((N+1 : ℕ) : ℕ∞) ≤ oneStreamTime η a β x := by
        unfold oneStreamTime
        refine le_iInf (fun n => le_iInf (fun hn => ?_))
        have hn' : N < n := by
          by_contra ht
          exact h ⟨n, Nat.le_of_not_gt ht, hn.1, hn.2⟩
        exact_mod_cast hn'
      exact (by exact_mod_cast Nat.lt_succ_self N : (N : ℕ∞) < ((N+1 : ℕ) : ℕ∞)).trans_le hb
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : n ≤ N ∧ 1 ≤ n
  · have hm : Measurable (fun xs => oneStreamStat η a xs n) := by
      unfold oneStreamStat
      fun_prop
    simpa only [hn.1,hn.2,true_and] using measurableSet_le measurable_const hm
  · simp [← and_assoc,hn]

end MetricMinTest.Supplement
end

/- ExactQueriedSurvivors -/
section
namespace MetricMinTest.Supplement

theorem seqStatus_pending_label_mem {ι : Type} (tests : List (Test ι))
    (xs : List ℝ) (z : ι) (h : seqStatus tests xs = Sum.inl z) :
    z ∈ tests.map Prod.fst := by
  induction tests generalizing xs with
  | nil => cases h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    change (match firstCrossing a η β N xs with
      | some m => seqStatus qs (xs.drop m)
      | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inl z at h
    cases hf : firstCrossing a η β N xs with
    | none =>
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inl z at h
      split at h
      · cases h
      · simp [(Sum.inl.inj h : j = z)]
    | some m =>
      rw [hf] at h
      exact List.mem_cons_of_mem _ (ih _ h)

open Classical in
/-- Every cleanup gate refers to a member of the one screening survivor list,
even if the cleanup stops early and never queries some of the other members. -/
theorem twoPhase_gated_label_is_survivor {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (z : ι) (m : ℕ) :
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  cleanupGate (twoPhase d γ δ Z r w ord) ξ ω z T1 m →
    z ∈ survivors ((twoPhase d γ δ Z r w ord).hist ξ ω T1) := by
  intro L' T1 stat survivors tests ⟨n,hs,hq,_,_⟩
  let T := twoPhase d γ δ Z r w ord
  let h := T.hist ξ ω n
  have hh := hist_length_le_or_stopped T ξ ω n
  have hn : h.length = n := by
    by_contra ht
    have hle : h.length ≤ n := hh.1
    have hc := hh.2 (show h.length < n by omega)
    rw [hq] at hc
    cases hc
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = some z at hq
  rw [if_neg (by omega)] at hq
  have he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inl z := by
    cases hx : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl i => rw [hx] at hq; exact congrArg Sum.inl (Option.some.inj hq)
    | inr b => rw [hx] at hq; cases hq
  have hmem := seqStatus_pending_label_mem _ _ z he
  change z ∈ ((survivors (h.take T1)).map _).map Prod.fst at hmem
  rw [List.map_map] at hmem
  change z ∈ (survivors (h.take T1)).map id at hmem
  rw [List.map_id, hist_take_eq_hist T ξ ω n T1 (show T1 ≤ h.length by omega)] at hmem
  exact hmem

end MetricMinTest.Supplement
end

/- ExactWeightedUnion -/
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- Countable adaptive-branch union bound. Per recorded run, a target may be
queried at only one offset, and the union of possible queried targets is a
subset of the finite list whose count set each allowed error. -/
theorem counted_gate_weighted_union {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Finset ι)
    (G C : ι × (ℕ × ℕ) → Set Ω) (e : ℝ≥0∞)
    (hG : ∀ i, MeasurableSet (G i))
    (hcard : ∀ z m M x, x ∈ G (z,m,M) → z ∈ S x ∧ M = (S x).card)
    (hunique : ∀ z (a b : ℕ × ℕ) x, x ∈ G (z,a) → x ∈ G (z,b) → a = b)
    (hp : ∀ i, μ (G i ∩ C i) ≤ (e * (i.2.2 : ℝ≥0∞)⁻¹) * μ (G i)) :
    μ (⋃ i, G i ∩ C i) ≤ e := by
  classical
  let f (i : ι × (ℕ × ℕ)) : Ω → ℝ≥0∞ :=
    (G i).indicator (fun _ => e * (i.2.2 : ℝ≥0∞)⁻¹)
  have hf (i : ι × (ℕ × ℕ)) : Measurable (f i) :=
    measurable_const.indicator (hG i)
  have hsum (x : Ω) : (∑' i, f i x) ≤ e := by
    let active (z : ι) := ∃ a : ℕ × ℕ, x ∈ G (z,a)
    have hsingle (z : ι) : (∑' a : ℕ × ℕ, f (z,a) x) =
        if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0 := by
      by_cases ha : active z
      · obtain ⟨a,hax⟩ := ha
        rw [if_pos ⟨a,hax⟩, tsum_eq_single a]
        · unfold f
          rw [Set.indicator_of_mem hax, (hcard z a.1 a.2 x hax).2]
        · intro b hb
          exact Set.indicator_of_notMem (fun hbx => hb (hunique z b a x hbx hax)) _
      · rw [if_neg ha]
        have he : (fun a : ℕ × ℕ => f (z,a) x) = fun _ => 0 := by
          funext a
          exact Set.indicator_of_notMem (fun hh => ha ⟨a,hh⟩) _
        rw [he, tsum_zero]
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp_rw [hsingle]
    have heq : (∑ z : ι, if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0) =
        ∑ z ∈ S x, if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hnot
      exact if_neg (fun ⟨a,ha⟩ => hnot (hcard z a.1 a.2 x ha).1)
    rw [heq]
    have heq' : (∑ z ∈ S x, if active z then e * ((S x).card : ℝ≥0∞)⁻¹ else 0) =
        e * (∑ z ∈ S x, if active z then ((S x).card : ℝ≥0∞)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      split <;> simp
    rw [heq']
    exact (mul_le_mul' le_rfl (sum_survivor_error_shares_le_one (S x) active)).trans_eq (mul_one e)
  calc
    _ ≤ ∑' i, μ (G i ∩ C i) := measure_iUnion_le _
    _ ≤ ∑' i, (e * (i.2.2 : ℝ≥0∞)⁻¹) * μ (G i) := ENNReal.tsum_le_tsum hp
    _ = ∑' i, ∫⁻ x, f i x ∂μ := by simp_rw [f, lintegral_indicator_const (hG _)]
    _ = ∫⁻ x, ∑' i, f i x ∂μ := (lintegral_tsum (fun i => (hf i).aemeasurable)).symm
    _ ≤ ∫⁻ _ : Ω, e ∂μ := lintegral_mono hsum
    _ = e := by rw [lintegral_const, measure_univ, mul_one]

end MetricMinTest.Supplement
end

/- ExactPositiveProbability -/
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

open Classical in
/-- The actual terminal rejection probability is at most the single total
cleanup error budget. The cutoff is computed from all surviving targets, even
when some are never reached. -/
theorem twoPhase_positive_error_from_capped_streams {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed] (e : ℝ≥0∞) :
  let T := twoPhase d γ δ Z r w ord
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let cap (M : ℕ) : ℕ := ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log (M : ℝ))⌉₊
  let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
  (∀ j ∈ Z, ∀ M : ℕ, 0 < M →
    Measure.infinitePi (fun _ : ℕ => ν j) {xs | (cap M : ℕ∞) <
      oneStreamTime (γ-r) r L' xs} ≤ e * (M : ℝ≥0∞)⁻¹) →
  (seed.prod σ) {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
    T.accept p.1 (T.hist p.1 p.2 n) = false} ≤ e := by
  intro T L' T1 stat survivors cap σ hstream
  let μ := seed.prod σ
  let Ω := (ℕ → ι) × Tape ι
  let I := ι × (ℕ × ℕ)
  let F (h : List (ι × ℝ)) := (survivors (h.take T1)).length
  let S (p : Ω) : Finset ι := (survivors ((T.hist p.1 p.2 T1).take T1)).toFinset
  let G (i : I) : Set Ω := {p |
    cleanupGate T p.1 p.2 i.1 T1 i.2.1 ∧ F (T.hist p.1 p.2 T1) = i.2.2}
  let E (M : ℕ) : Set (ℕ → ℝ) := {xs | (cap M : ℕ∞) < oneStreamTime (γ-r) r L' xs}
  let shift (i : I) (ω : Tape ι) (t : ℕ) := ω i.1 (i.2.1+t)
  let C₀ (i : I) := shift i ⁻¹' E i.2.2
  let C (i : I) : Set Ω := Prod.snd ⁻¹' C₀ i
  have ht (p : Ω) : (T.hist p.1 p.2 T1).take T1 = T.hist p.1 p.2 T1 :=
    List.take_of_length_le (hist_length_le_or_stopped T p.1 p.2 T1).1
  have hG (i : I) : MeasurableSet (G i) :=
    twoPhase_counted_gate_measurable d γ δ Z r w ord i.1 i.2.1 i.2.2
  have hcard (z m M) (p : Ω) (h : p ∈ G (z,m,M)) : z ∈ S p ∧ M = (S p).card := by
    obtain ⟨hg,hM⟩ := h
    change F (T.hist p.1 p.2 T1) = M at hM
    unfold S
    rw [ht p, List.toFinset_card_of_nodup (hnd.filter _)]
    refine ⟨List.mem_toFinset.mpr
      (twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 z m hg), ?_⟩
    simpa only [F, ht p] using hM.symm
  have hu (z) (a b : ℕ × ℕ) (p : Ω) (ha : p ∈ G (z,a)) (hb : p ∈ G (z,b)) : a = b :=
    Prod.ext (cleanupGate_offset_unique T p.1 p.2 z T1 a.1 b.1 ha.1 hb.1)
      (ha.2.symm.trans hb.2)
  have hE (M : ℕ) : MeasurableSet (E M) := stream_failure_measurable (γ-r) r L' (cap M)
  have hC₀ (i : I) : MeasurableSet (C₀ i) :=
    (measurable_pi_lambda _ (fun t =>
      (measurable_pi_apply (i.2.1+t)).comp (measurable_pi_apply i.1))) (hE i.2.2)
  have hTape : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) σ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => ν j)
      (fun _ _ => measurable_id)
  have hp (i : I) : μ (G i ∩ C i) ≤ (e * (i.2.2 : ℝ≥0∞)⁻¹) * μ (G i) := by
    by_cases hem : (G i).Nonempty
    · obtain ⟨p,hp⟩ := hem
      have hz := twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 i.1 i.2.1 hp.1
      have hzZ : i.1 ∈ Z := by
        change i.1 ∈ ord.filter _ at hz
        exact (of_decide_eq_true (List.mem_filter.mp hz).2 :
          i.1 ∈ Z ∧ ∀ t ≤ T1, stat i.1 (T.hist p.1 p.2 T1) t < L').1
      have hM : 0 < i.2.2 := by
        have hh : F (T.hist p.1 p.2 T1) = i.2.2 := hp.2
        rw [← hh]
        change 0 < (survivors ((T.hist p.1 p.2 T1).take T1)).length
        rw [ht p]
        exact List.length_pos_of_mem hz
      have hind : μ (G i ∩ C i) = μ (G i) * μ (C i) := by
        apply prod_gate_and_tape_event seed σ (G i) (C₀ i) (hG i) (hC₀ i)
        intro ξ
        exact countedGate_independent_suffix_event T ξ σ hTape i.1 T1 i.2.1 i.2.2 F
          (E i.2.2) (hE i.2.2) ((measurable_const.prodMk measurable_id) (hG i))
      have hc : μ (C i) ≤ e * (i.2.2 : ℝ≥0∞)⁻¹ := by
        change (seed.prod σ) (Prod.snd ⁻¹' C₀ i) ≤ _
        rw [Measure.prod_apply (measurable_snd (hC₀ i))]
        change (∫⁻ _ : ℕ → ι, σ (C₀ i) ∂seed) ≤ _
        rw [lintegral_const, measure_univ, mul_one]
        let tail : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (i.2.1+t)
        have htail : Measurable tail := measurable_pi_lambda _ (fun t => measurable_pi_apply _)
        change σ ((fun ω : Tape ι => ω i.1) ⁻¹' (tail ⁻¹' E i.2.2)) ≤ _
        rw [← Measure.map_apply (measurable_pi_apply i.1) (htail (hE i.2.2))]
        change ((Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))).map
          (fun ω : Tape ι => ω i.1)) (tail ⁻¹' E i.2.2) ≤ _
        rw [Measure.infinitePi_map_eval, ← Measure.map_apply htail (hE i.2.2)]
        change ((Measure.infinitePi (fun _ : ℕ => ν i.1)).map
          (fun xs (t : ℕ) => xs (i.2.1+t))) (E i.2.2) ≤ _
        rw [iid_tail_map]
        exact hstream i.1 hzZ i.2.2 hM
      rw [hind, mul_comm (μ (G i))]
      exact mul_le_mul' hc le_rfl
    · have hzero : G i = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
      simp [hzero]
  refine (measure_mono ?_).trans (counted_gate_weighted_union μ S G C e hG hcard hu hp)
  rintro p ⟨N,hstop,hrej⟩
  obtain ⟨z,hz,m,hgate,hfail⟩ :=
    twoPhase_reject_subset_of_counted_stream_failures d γ δ Z r w ord p.1 p.2 N hnd hγ hδ hstop hrej
  let M := (survivors (T.hist p.1 p.2 T1)).length
  refine Set.mem_iUnion.2 ⟨(z,m,M), ⟨?_,hfail⟩⟩
  refine ⟨hgate,?_⟩
  change F (T.hist p.1 p.2 T1) = M
  change (survivors ((T.hist p.1 p.2 T1).take T1)).length = M
  exact congrArg (fun h => (survivors h).length) (ht p)

end MetricMinTest.Supplement
end

/- ExactPositiveFromPaper -/
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- The positive-instance success probability, expressed in the exact site's
validity format, follows from the capped A.1 positive-case input. -/
theorem twoPhase_positive_of_paper_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hnd : ord.Nodup) (P : Instance ι) (hP : IsPositive d γ P)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hγ : r < γ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i)
    (hA : ∀ j ∈ Z, γ ≤ P.mean j → ∀ (ε : ℝ) (N : ℕ),
      0 < ε → max (4*Real.log (2/δ)) (32*Real.log (1/ε)) ≤ (N : ℝ)*(γ-r)^2 →
      Measure.infinitePi (fun _ : ℕ => P.law j)
        {xs | (N : ℕ∞) < oneStreamTime (γ-r) r (Real.log (2/δ)) xs} ≤ ENNReal.ofReal ε) :
    let T := twoPhase d γ δ Z r w ord
    ENNReal.ofReal (1 - δ) ≤ (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} := by
  classical
  intro T
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  let seed := Measure.infinitePi (fun _ : ℕ => drawLaw w)
  let μ := seed.prod (streamLaw P)
  let A : Set ((ℕ → ι) × Tape ι) := {p | T.Accepts p.1 p.2}
  let R : Set ((ℕ → ι) × Tape ι) := {p | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
    T.accept p.1 (T.hist p.1 p.2 n) = false}
  have hr : μ R ≤ ENNReal.ofReal (δ/2) := by
    apply twoPhase_positive_error_from_capped_streams d γ δ Z r w ord hnd hγ hδ
      P.law seed (ENNReal.ofReal (δ/2))
    intro j hj M hM
    let N : ℕ := ⌈32 * ((γ-r)^2)⁻¹ * (Real.log (2/δ) + Real.log (M : ℝ))⌉₊
    obtain ⟨he,hcap⟩ := cleanup_cap_meets_single_stream_bound δ (γ-r) M hδ (sub_pos.mpr hγ) hM
    have H := hA j hj (hP.2 j) (δ/(2*(M : ℝ))) N he hcap
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    have hid : δ/(2*(M : ℝ)) = (δ/2)/(M : ℝ) := by ring
    rw [hid, ENNReal.ofReal_div_of_pos hm, ENNReal.ofReal_natCast, div_eq_mul_inv] at H
    exact H
  have hsub : Aᶜ ⊆ R := by
    intro p hp
    have hex : ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none := by
      by_contra ht
      apply twoPhase_stops_on_every_input d γ δ Z r w ord p.1 p.2
      change T.stopTime p.1 p.2 = ⊤
      unfold Tester.stopTime
      apply top_unique
      exact le_iInf (fun n => le_iInf (fun hn => (ht ⟨n,hn⟩).elim))
    obtain ⟨n,hn⟩ := hex
    refine ⟨n,hn,?_⟩
    cases he : T.accept p.1 (T.hist p.1 p.2 n)
    · rfl
    · exact (hp ⟨n,hn,he⟩).elim
  have hAmeas : MeasurableSet A := twoPhase_terminal_measurable d γ δ Z r w ord
  have hbad : μ Aᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hsub).trans (hr.trans (ENNReal.ofReal_le_ofReal (by linarith [hδ.1])))
  have heq : μ A = 1 - μ Aᶜ := by
    calc
      μ A = μ (Aᶜ)ᶜ := by rw [compl_compl]
      _ = 1 - μ Aᶜ := by rw [measure_compl hAmeas.compl (measure_ne_top μ _), measure_univ]
  change ENNReal.ofReal (1 - δ) ≤ μ A
  rw [ENNReal.ofReal_sub 1 hδ.1.le, ENNReal.ofReal_one, heq]
  exact tsub_le_tsub_left hbad 1

end MetricMinTest.Supplement
end

/- ExactValidityFromPaper -/
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- All the exact validity clauses, conditional on the three separately
verified single-stage numerical bounds. This theorem does not assert cost. -/
theorem twoPhase_valid_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (hC : IsRCover d Z r)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hγ : r < γ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hB : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₀ : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₁ : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z, γ ≤ P.mean j →
      ∀ (ε : ℝ) (N : ℕ), 0 < ε →
      max (4*Real.log (2/δ)) (32*Real.log (1/ε)) ≤ (N : ℝ)*(γ-r)^2 →
      Measure.infinitePi (fun _ : ℕ => P.law j)
        {xs | (N : ℕ∞) < oneStreamTime (γ-r) r (Real.log (2/δ)) xs} ≤ ENNReal.ofReal ε) :
    (twoPhase d γ δ Z r w ord).IsValid d γ δ := by
  let T := twoPhase d γ δ Z r w ord
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  have hprob : IsProbabilityMeasure T.μξ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w)))
  refine ⟨hprob, twoPhase_terminal_measurable d γ δ Z r w ord,
    twoPhase_stopTime_measurable d γ δ Z r w ord, fun P hP => ⟨?_,?_,?_⟩⟩
  · have he : {p : T.Ξ × Tape ι | T.stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun p => twoPhase_stops_on_every_input d γ δ Z r w ord p.1 p.2
    change (T.μξ.prod (streamLaw P)) {p : T.Ξ × Tape ι | T.stopTime p.1 p.2 = ⊤} = 0
    rw [he, measure_empty]
  · intro hbad
    exact twoPhase_null_for_violating d γ δ Z r w ord hord hnd P hP hδ.1 hC hbad hw hf
      (hB P hP) (hA₀ P hP)
  · intro hpos
    exact twoPhase_positive_of_paper_bound d γ δ Z r w ord hnd P hpos hδ hγ hw hW (hA₁ P hpos)

end MetricMinTest.Supplement
end

/- ExactCleanupConsumed -/
section
namespace MetricMinTest.Supplement

/-- Count exactly the observations consumed by sequential capped tests on a
recorded suffix, ignoring any padding after the decision. -/
noncomputable def seqConsumed {ι : Type} : List (Test ι) → List ℝ → ℕ
  | [], _ => 0
  | q :: qs, xs =>
    match firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 xs with
    | some m => m + seqConsumed qs (xs.drop m)
    | none => min q.2.2.2.2 xs.length

theorem seqConsumed_le_length {ι : Type} (tests : List (Test ι)) (xs : List ℝ) :
    seqConsumed tests xs ≤ xs.length := by
  classical
  induction tests generalizing xs with
  | nil => simp [seqConsumed]
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none => simp [seqConsumed,hf]
    | some m =>
      have hb := List.find?_some hf
      have hm : m ≤ xs.length := (of_decide_eq_true hb :
        m ≤ xs.length ∧ β ≤ oneStreamStat η a (fun t => xs.getD t 0) m).1
      have hh := ih (xs.drop m)
      simp only [List.length_drop] at hh
      simp only [seqConsumed,hf]
      omega

/-- The measured consumption is sufficient to replay a terminal decision. -/
theorem seqStatus_terminal_at_consumed {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (b : Bool) (h : seqStatus tests xs = Sum.inr b) :
    seqStatus tests (xs.take (seqConsumed tests xs)) = Sum.inr b := by
  classical
  induction tests generalizing xs with
  | nil => exact h
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      by_cases hN : N ≤ xs.length
      · have ht := firstCrossing_none_take a η β N xs N hf
        rw [if_pos hN] at h
        have hb := Sum.inr.inj h
        subst b
        simp only [seqConsumed,hf,min_eq_left hN]
        change (match firstCrossing a η β N (xs.take N) with
          | some m => seqStatus qs ((xs.take N).drop m)
          | none => if N ≤ (xs.take N).length then Sum.inr false else Sum.inl j) = Sum.inr false
        rw [ht]
        change (if N ≤ (xs.take N).length then Sum.inr false else Sum.inl j) = _
        simp [hN]
      · rw [if_neg hN] at h
        cases h
    | some m =>
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      have hp := ih (xs.drop m) h
      let k := seqConsumed qs (xs.drop m)
      simp only [seqConsumed,hf]
      change seqStatus ((j,a,η,β,N) :: qs) (xs.take (m+k)) = Sum.inr b
      have hsome := firstCrossing_take a η β N xs m (m+k) hf
      rw [if_pos (Nat.le_add_right _ _)] at hsome
      rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take, Nat.add_sub_cancel_left]
      exact hp

end MetricMinTest.Supplement
end

/- ExactCleanupClock -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- The measured cleanup count plus the deterministic screening horizon is
enough to reach a terminal state, even in a padded terminal trace. -/
theorem twoPhase_stopTime_le_screen_plus_consumed {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ)
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  (twoPhase d γ δ Z r w ord).stopTime ξ ω ≤
    ((T1 + seqConsumed (tests (h.take T1)) ((h.drop T1).map Prod.snd) : ℕ) : ℕ∞) := by
  intro h L' T1 stat survivors tests
  let T := twoPhase d γ δ Z r w ord
  let k := seqConsumed (tests (h.take T1)) ((h.drop T1).map Prod.snd)
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = none at hstop
  have hh : ¬ h.length < T1 := by
    intro ht
    rw [if_pos ht] at hstop
    cases hstop
  rw [if_neg hh] at hstop
  have hterm : ∃ b, seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr b := by
    cases he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl j => rw [he] at hstop; cases hstop
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := hterm
  have hk : T1+k ≤ h.length := by
    have hc : k ≤ ((h.drop T1).map Prod.snd).length := seqConsumed_le_length _ _
    simp only [List.length_map, List.length_drop] at hc
    omega
  have hshort := seqStatus_terminal_at_consumed _ _ b hb
  change seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take k) = Sum.inr b at hshort
  have hq : T.next ξ (T.hist ξ ω (T1+k)) = none := by
    rw [← hist_take_eq_hist T ξ ω N (T1+k) hk]
    change (if (h.take (T1+k)).length < T1 then some (ξ (h.take (T1+k)).length)
      else (seqStatus (tests ((h.take (T1+k)).take T1))
        (((h.take (T1+k)).drop T1).map Prod.snd)).elim some (fun _ => none)) = none
    have hr : ¬ (h.take (T1+k)).length < T1 := by rw [List.length_take]; omega
    rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+k),
      List.drop_take, List.map_take, Nat.add_sub_cancel_left, hshort]
    rfl
  change T.stopTime ξ ω ≤ ((T1+k : ℕ) : ℕ∞)
  unfold Tester.stopTime
  exact iInf_le_of_le (T1+k) (iInf_le _ hq)

end MetricMinTest.Supplement
end

/- ExactCleanupDuration -/
section
namespace MetricMinTest.Supplement

/-- A cleanup block is certified by its first crossing (or exhausting its
cap) and by absence of any earlier crossing. This suffices to identify its
duration on the original sample stream, independently of any later samples. -/
theorem capped_time_eq_of_certificate (a η β : ℝ) (N n : ℕ) (X : ℕ → ℝ)
    (hnN : n ≤ N)
    (hno : ∀ t, 1 ≤ t → t < n → oneStreamStat η a X t < β)
    (hstop : n = N ∨ (1 ≤ n ∧ β ≤ oneStreamStat η a X n)) :
    min (N : ℕ∞) (oneStreamTime η a β X) = (n : ℕ∞) := by
  apply le_antisymm
  · rcases hstop with he | hc
    · rw [he]
      exact min_le_left _ _
    · apply (min_le_right _ _).trans
      unfold oneStreamTime
      exact iInf_le_of_le n (iInf_le _ hc)
  · apply le_min (by exact_mod_cast hnN)
    unfold oneStreamTime
    refine le_iInf (fun t => le_iInf (fun ht => ?_))
    have ht' : n ≤ t := by
      by_contra hb
      exact not_lt_of_ge ht.2 (hno t ht.1 (Nat.lt_of_not_ge hb))
    exact_mod_cast ht'

/-- The selected first crossing supplies that exact capped-time certificate
on the local segment; a valid trace may transfer it to its original stream. -/
theorem firstCrossing_some_certificate (a η β : ℝ) (N n : ℕ) (xs : List ℝ)
    (h : firstCrossing a η β N xs = some n) :
    n ≤ N ∧ n ≤ xs.length ∧
    (∀ t, 1 ≤ t → t < n → oneStreamStat η a (fun s => xs.getD s 0) t < β) ∧
    1 ≤ n ∧ β ≤ oneStreamStat η a (fun s => xs.getD s 0) n := by
  classical
  have hn := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
  have hc := List.find?_some h
  have hc' : n ≤ xs.length ∧ β ≤ oneStreamStat η a (fun s => xs.getD s 0) n :=
    of_decide_eq_true hc
  refine ⟨by omega,hc'.1,?_,hn.1,hc'.2⟩
  intro t ht1 htn
  have hnone := firstCrossing_take a η β N xs n t h
  rw [if_neg (Nat.not_le.mpr htn)] at hnone
  by_contra he
  have hstat := le_of_not_gt he
  unfold firstCrossing at hnone
  have htN : t < 1+N := by omega
  have htlen : t ≤ (xs.take t).length := by simp; omega
  exact List.find?_eq_none.mp hnone t (List.mem_range'_1.mpr ⟨ht1,htN⟩)
    (decide_eq_true ⟨htlen, (oneStreamStat_take xs t t le_rfl) ▸ hstat⟩)

/-- An exhausted segment with enough recorded observations has no crossing
before its cap. -/
theorem firstCrossing_none_certificate (a η β : ℝ) (N : ℕ) (xs : List ℝ)
    (hlen : N ≤ xs.length) (h : firstCrossing a η β N xs = none) :
    ∀ t, 1 ≤ t → t ≤ N → oneStreamStat η a (fun s => xs.getD s 0) t < β := by
  classical
  unfold firstCrossing at h
  intro t ht1 ht
  by_contra he
  exact List.find?_eq_none.mp h t (List.mem_range'_1.mpr ⟨ht1,by omega⟩)
    (decide_eq_true ⟨ht.trans hlen,le_of_not_gt he⟩)

end MetricMinTest.Supplement
end

/- ExactGatedIntegral -/
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- Event factorization implies factorization of the expected nonnegative
cost under an adaptive gate, without requiring the cost to be bounded. -/
theorem lintegral_gate_of_event_product {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (G : Set Ω) (hG : MeasurableSet G) (f : Ω → E) (hf : Measurable f)
    (cost : E → ℝ≥0∞) (hc : Measurable cost)
    (hind : ∀ B : Set E, MeasurableSet B → μ (G ∩ f ⁻¹' B) = μ G * μ (f ⁻¹' B)) :
    (∫⁻ x, G.indicator (cost ∘ f) x ∂μ) = μ G * (∫⁻ x, cost (f x) ∂μ) := by
  have he : (μ.restrict G).map f = μ G • μ.map f := by
    ext B hB
    rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Set.inter_comm, hind B hB,
      Measure.smul_apply, Measure.map_apply hf hB]
    rfl
  calc
    _ = ∫⁻ x in G, cost (f x) ∂μ := lintegral_indicator hG _
    _ = ∫⁻ y, cost y ∂((μ.restrict G).map f) := (lintegral_map hc hf).symm
    _ = μ G * (∫⁻ y, cost y ∂(μ.map f)) := by rw [he, lintegral_smul_measure]; rfl
    _ = _ := congrArg (fun x => μ G * x) (lintegral_map hc hf)

end MetricMinTest.Supplement
end

/- ExactStreamTimeMeasurable -/
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

theorem oneStreamTime_measurable (η a β : ℝ) :
    Measurable (fun xs : ℕ → ℝ => (oneStreamTime η a β xs : ℝ≥0∞)) := by
  classical
  simp only [oneStreamTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  have he : (fun xs : ℕ → ℝ => ⨅ (_ : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun xs : ℕ → ℝ => if 1 ≤ n ∧ β ≤ oneStreamStat η a xs n then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext xs
    by_cases h : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  have hh : Measurable (fun xs => oneStreamStat η a xs n) := by
    unfold oneStreamStat
    fun_prop
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const hh)

end MetricMinTest.Supplement
end

/- ExactCleanupMeanGate -/
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- At each possible cleanup start, the conditional expected cost is that of an
ordinary fresh stream, regardless of earlier test outcomes. -/
theorem twoPhase_gated_stream_mean {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (j : ι) (start m : ℕ) (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed]
    (cost : (ℕ → ℝ) → ℝ≥0∞) (hc : Measurable cost) :
    let T := twoPhase d γ δ Z r w ord
    let Ω := (ℕ → ι) × Tape ι
    let G : Set Ω := {p | cleanupGate T p.1 p.2 j start m}
    let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
    let μ := seed.prod σ
    (∫⁻ p, G.indicator (fun p => cost (fun t => p.2 j (m+t))) p ∂μ) =
      μ G * (∫⁻ xs, cost xs ∂(Measure.infinitePi (fun _ : ℕ => ν j))) := by
  intro T Ω G σ μ
  let f₀ : Tape ι → (ℕ → ℝ) := fun ω t => ω j (m+t)
  let f : Ω → (ℕ → ℝ) := f₀ ∘ Prod.snd
  have hf₀ : Measurable f₀ := measurable_pi_lambda _
    (fun t => (measurable_pi_apply (m+t)).comp (measurable_pi_apply j))
  have hf : Measurable f := hf₀.comp measurable_snd
  have hG : MeasurableSet G := twoPhase_cleanupGate_measurable d γ δ Z r w ord j start m
  have hTape : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) σ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => ν j)
      (fun _ _ => measurable_id)
  have he (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) : μ (G ∩ f ⁻¹' B) = μ G * μ (f ⁻¹' B) := by
    apply prod_gate_and_tape_event seed σ G (f₀ ⁻¹' B) hG (hf₀ hB)
    intro ξ
    have hg₀ : MeasurableSet {ω : Tape ι | cleanupGate T ξ ω j start m} := by
      change MeasurableSet ((fun ω : Tape ι => (ξ,ω)) ⁻¹' G)
      exact (measurable_const.prodMk measurable_id) hG
    have hg : MeasurableSet {ω : Tape ι | cleanupGate T ξ ω j start m ∧
        (fun _ : List (ι × ℝ) => 0) (T.hist ξ ω start) = 0} := by
      simpa only [and_true] using hg₀
    change σ ({ω : Tape ι | cleanupGate T ξ ω j start m} ∩
      {ω | (fun t => ω j (m+t)) ∈ B}) =
        σ {ω | cleanupGate T ξ ω j start m} * σ {ω | (fun t => ω j (m+t)) ∈ B}
    simpa only [and_true] using countedGate_independent_suffix_event T ξ σ hTape j start m 0
      (fun _ => 0) B hB hg
  have hmap (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
      μ.map f B = Measure.infinitePi (fun _ : ℕ => ν j) B := by
    rw [Measure.map_apply hf hB]
    change (seed.prod σ) (Prod.snd ⁻¹' (f₀ ⁻¹' B)) = _
    rw [Measure.prod_apply (measurable_snd (hf₀ hB))]
    change (∫⁻ _ : ℕ → ι, σ (f₀ ⁻¹' B) ∂seed) = _
    rw [lintegral_const, measure_univ, mul_one]
    let tail : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
    have htail : Measurable tail := measurable_pi_lambda _ (fun t => measurable_pi_apply _)
    change σ ((fun ω : Tape ι => ω j) ⁻¹' (tail ⁻¹' B)) = _
    rw [← Measure.map_apply (measurable_pi_apply j) (htail hB)]
    change ((Measure.infinitePi (fun k => Measure.infinitePi (fun _ : ℕ => ν k))).map
      (fun ω : Tape ι => ω j)) (tail ⁻¹' B) = _
    rw [Measure.infinitePi_map_eval, ← Measure.map_apply htail hB]
    change ((Measure.infinitePi (fun _ : ℕ => ν j)).map (fun xs (t : ℕ) => xs (m+t))) B = _
    rw [iid_tail_map]
  have hμ : μ.map f = Measure.infinitePi (fun _ : ℕ => ν j) := Measure.ext hmap
  change (∫⁻ x, G.indicator (cost ∘ f) x ∂μ) = _
  rw [lintegral_gate_of_event_product μ G hG f hf cost hc he, ← lintegral_map hc hf, hμ]

end MetricMinTest.Supplement
end

/- ExactCleanupGateCount -/
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- Over all possible offsets, the expected number of actual cleanup starts
cannot exceed the expected number of candidates left by screening. -/
theorem sum_gate_measures_le_expected_survivors {Ω ι : Type}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (S : Ω → Finset ι) (G : ι × ℕ → Set Ω)
    (hG : ∀ i, MeasurableSet (G i))
    (hmem : ∀ z m x, x ∈ G (z,m) → z ∈ S x)
    (hunique : ∀ z m n x, x ∈ G (z,m) → x ∈ G (z,n) → m = n) :
    (∑' i, μ (G i)) ≤ ∫⁻ x, ((S x).card : ℝ≥0∞) ∂μ := by
  let f (i : ι × ℕ) : Ω → ℝ≥0∞ := (G i).indicator (fun _ => 1)
  have hf (i : ι × ℕ) : Measurable (f i) := measurable_const.indicator (hG i)
  have hsum (x : Ω) : (∑' i, f i x) ≤ ((S x).card : ℝ≥0∞) := by
    let active (z : ι) := ∃ m : ℕ, x ∈ G (z,m)
    have hsingle (z : ι) : (∑' m : ℕ, f (z,m) x) = if active z then 1 else 0 := by
      by_cases ha : active z
      · obtain ⟨m,hm⟩ := ha
        rw [if_pos ⟨m,hm⟩, tsum_eq_single m]
        · exact Set.indicator_of_mem hm _
        · intro n hn
          exact Set.indicator_of_notMem (fun hx => hn (hunique z n m x hx hm)) _
      · rw [if_neg ha]
        have he : (fun m : ℕ => f (z,m) x) = fun _ => 0 := by
          funext m
          exact Set.indicator_of_notMem (fun hh => ha ⟨m,hh⟩) _
        rw [he, tsum_zero]
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp_rw [hsingle]
    have heq : (∑ z : ι, if active z then (1 : ℝ≥0∞) else 0) =
        ∑ z ∈ S x, if active z then (1 : ℝ≥0∞) else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hnot
      exact if_neg (fun ⟨m,hm⟩ => hnot (hmem z m x hm))
    rw [heq]
    calc
      _ ≤ ∑ _z ∈ S x, (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro z _
        split <;> simp
      _ = _ := by simp
  calc
    _ = ∑' i, ∫⁻ x, f i x ∂μ := by simp_rw [f, lintegral_indicator_const (hG _), one_mul]
    _ = ∫⁻ x, ∑' i, f i x ∂μ := (lintegral_tsum (fun i => (hf i).aemeasurable)).symm
    _ ≤ _ := lintegral_mono hsum

end MetricMinTest.Supplement
end

/- ExactCleanupTrace -/
section
namespace MetricMinTest.Supplement

/-- Certificate carried by a queried block of the cleanup trace. -/
def CleanupPiece {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (q : Test ι) (k n : ℕ) : Prop :=
  q ∈ tests ∧ 0 < n ∧ n ≤ q.2.2.2.2 ∧ k+n ≤ xs.length ∧
  (∀ t, 1 ≤ t → t < n →
    oneStreamStat q.2.2.1 q.2.1 (fun s => (xs.drop k).getD s 0) t < q.2.2.2.1) ∧
  (n = q.2.2.2.2 ∨ (1 ≤ n ∧ q.2.2.2.1 ≤
    oneStreamStat q.2.2.1 q.2.1 (fun s => (xs.drop k).getD s 0) n)) ∧
  (∀ t, t < n → seqStatus tests (xs.take (k+t)) = Sum.inl q.1) ∧
  (∀ t, t < k → seqStatus tests (xs.take t) ≠ Sum.inl q.1)

/-- Decompose the cleanup cost into nonduplicate queried blocks, with precise
prefix, first-query and crossing certificates for each. -/
theorem seqConsumed_certified_trace {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (b : Bool) (h : seqStatus tests xs = Sum.inr b)
    (hnd : (tests.map Prod.fst).Nodup) (hcap : ∀ q ∈ tests, 0 < q.2.2.2.2) :
    ∃ tr : List (Test ι × ℕ × ℕ),
      (tr.map (fun p => p.1.1)).Nodup ∧ (tr.map (fun p => p.2.2)).sum = seqConsumed tests xs ∧
      ∀ p ∈ tr, CleanupPiece tests xs p.1 p.2.1 p.2.2 := by
  classical
  induction tests generalizing xs with
  | nil => exact ⟨[], by simp, by simp [seqConsumed], by simp⟩
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    have hNpos : 0 < N := hcap (j,a,η,β,N) List.mem_cons_self
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      rw [hf] at h
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at h
      have hN : N ≤ xs.length := by
        by_contra he
        rw [if_neg he] at h
        cases h
      refine ⟨[((j,a,η,β,N),0,N)], by simp, by simp [seqConsumed,hf,min_eq_left hN], ?_⟩
      intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      refine ⟨List.mem_cons_self,hNpos,le_rfl,by simpa,?_,Or.inl rfl,?_,fun t ht => by change t < 0 at ht; omega⟩
      · intro t h1 ht
        simpa using firstCrossing_none_certificate a η β N xs hN hf t h1 ht.le
      · intro t ht
        change t < N at ht
        simp only [Nat.zero_add]
        exact seqStatus_cons_pending j a η β N qs _
          (firstCrossing_none_take a η β N xs t hf) (by simp; omega)
    | some m =>
      obtain ⟨hmN,hm,hno,hmpos,hcross⟩ := firstCrossing_some_certificate a η β N m xs hf
      rw [seqStatus_cons_crossing j a η β N qs xs m hf] at h
      have hnd' : j ∉ qs.map Prod.fst ∧ (qs.map Prod.fst).Nodup := by simpa using hnd
      obtain ⟨tr,htr,hcost,hpieces⟩ := ih (xs.drop m) h hnd'.2
        (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
      let shift : Test ι × ℕ × ℕ → Test ι × ℕ × ℕ := fun p => (p.1,m+p.2.1,p.2.2)
      refine ⟨((j,a,η,β,N),0,m) :: tr.map shift,?_,?_,?_⟩
      · simp only [List.map_cons, List.map_map, List.nodup_cons]
        change j ∉ tr.map (fun p => p.1.1) ∧ (tr.map (fun p => p.1.1)).Nodup
        refine ⟨?_,htr⟩
        intro hj
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hj
        exact hnd'.1 (List.mem_map.mpr ⟨p.1,(hpieces p hp).1,he⟩)
      · simp only [List.map_cons, List.map_map, List.sum_cons,seqConsumed,hf]
        change m + (tr.map (fun p => p.2.2)).sum = m + seqConsumed qs (xs.drop m)
        rw [hcost]
      · intro p hp
        rcases List.mem_cons.mp hp with he | hp
        · subst p
          refine ⟨List.mem_cons_self,hmpos,hmN,by simpa,?_,?_,?_,fun t ht => by change t < 0 at ht; omega⟩
          · simpa using hno
          · exact Or.inr ⟨hmpos,by simpa using hcross⟩
          · intro t ht
            change t < m at ht
            simp only [Nat.zero_add]
            have hnone := firstCrossing_take a η β N xs m t hf
            rw [if_neg (Nat.not_le.mpr ht)] at hnone
            exact seqStatus_cons_pending j a η β N qs _ hnone (by simp; omega)
        · obtain ⟨orig,horig,heq⟩ := List.mem_map.mp hp
          subst p
          obtain ⟨hq,hn,hnN,hlen,hprev,hend,hactive,hfirst⟩ := hpieces orig horig
          have hne : j ≠ orig.1.1 := fun hh => hnd'.1 (hh ▸ List.mem_map.mpr ⟨orig.1,hq,rfl⟩)
          change CleanupPiece ((j,a,η,β,N) :: qs) xs orig.1 (m+orig.2.1) orig.2.2
          refine ⟨List.mem_cons_of_mem _ hq,hn,hnN,?_,?_,?_,?_,?_⟩
          · simp only [List.length_drop] at hlen
            omega
          · simpa only [List.drop_drop, Nat.add_comm] using hprev
          · simpa only [List.drop_drop, Nat.add_comm] using hend
          · intro t ht
            have hsome := firstCrossing_take a η β N xs m (m+orig.2.1+t) hf
            rw [if_pos (by omega)] at hsome
            rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
            have he : m + orig.2.1 + t - m = orig.2.1+t := by omega
            rw [he]
            exact hactive t ht
          · intro t ht
            by_cases htm : t < m
            · have hnone := firstCrossing_take a η β N xs m t hf
              rw [if_neg (Nat.not_le.mpr htm)] at hnone
              rw [seqStatus_cons_pending j a η β N qs _ hnone (by simp; omega)]
              exact fun he => hne (Sum.inl.inj he)
            · have hsome := firstCrossing_take a η β N xs m t hf
              rw [if_pos (by omega)] at hsome
              rw [seqStatus_cons_crossing j a η β N qs _ m hsome, List.drop_take]
              exact hfirst (t-m) (by omega)

end MetricMinTest.Supplement
end

/- ExactCleanupTapePiece -/
section
namespace MetricMinTest.Supplement

open Classical in
/-- Each deterministic certified cleanup block actually reads the corresponding
original stream suffix; its counted duration is precisely the capped hitting time. -/
theorem twoPhase_cleanup_piece_on_tape {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (q : Test ι) (k n : ℕ) :
  let h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((survivors h).length : ℝ))⌉₊))
  CleanupPiece (tests (h.take T1)) ((h.drop T1).map Prod.snd) q k n →
  let m := streamCount q.1 (h.take (T1+k))
  cleanupGate (twoPhase d γ δ Z r w ord) ξ ω q.1 T1 m ∧
  min (q.2.2.2.2 : ℕ∞)
    (oneStreamTime q.2.2.1 q.2.1 q.2.2.2.1 (fun t => ω q.1 (m+t))) = (n : ℕ∞) := by
  intro h L' T1 stat survivors tests ⟨hq,hpos,hcap,hkn,hprev,hend,hactive,hfirst⟩ m
  have hlen : T1+k+n ≤ h.length := by
    simp only [List.length_map, List.length_drop] at hkn
    omega
  have hlabels : ∀ t, t < n → ∀ hv : T1+k+t < h.length, h[T1+k+t].1 = q.1 := by
    intro t ht hv
    have hreplay := hist_replay_label (twoPhase d γ δ Z r w ord) ξ ω N (T1+k+t) hv
    change (twoPhase d γ δ Z r w ord).next ξ (h.take (T1+k+t)) = some h[T1+k+t].1 at hreplay
    change (if (h.take (T1+k+t)).length < T1 then some (ξ (h.take (T1+k+t)).length)
      else (seqStatus (tests ((h.take (T1+k+t)).take T1))
        (((h.take (T1+k+t)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _ at hreplay
    have hlong : ¬ (h.take (T1+k+t)).length < T1 := by rw [List.length_take]; omega
    rw [if_neg hlong, List.take_take, min_eq_left (by omega : T1 ≤ T1+k+t),
      List.drop_take, List.map_take] at hreplay
    have he : T1+k+t-T1 = k+t := by omega
    rw [he, hactive t ht] at hreplay
    exact (Option.some.inj hreplay).symm

  have heq (t : ℕ) (ht : t ≤ n) :
      oneStreamStat q.2.2.1 q.2.1
        (fun s => (((h.drop T1).map Prod.snd).drop k).getD s 0) t =
      oneStreamStat q.2.2.1 q.2.1 (fun s => ω q.1 (m+s)) t := by
    rw [← List.map_drop, List.drop_drop]
    exact oneStreamStat_hist_tail (twoPhase d γ δ Z r w ord) ξ ω N q.1 (T1+k) t
      q.2.2.1 q.2.1 (by change T1+k+t ≤ h.length; omega)
      (fun s hs hv => hlabels s (hs.trans_le ht) hv)
  constructor
  · have hk : T1+k ≤ h.length := by
      simp only [List.length_map, List.length_drop] at hkn
      omega
    have hnext (u : ℕ) (hu : T1+u ≤ h.length) :
        (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω (T1+u)) =
        (seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u)).elim some (fun _ => none) := by
      rw [← hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+u) hu]
      change (if (h.take (T1+u)).length < T1 then some (ξ (h.take (T1+u)).length)
        else (seqStatus (tests ((h.take (T1+u)).take T1))
          (((h.take (T1+u)).drop T1).map Prod.snd)).elim some (fun _ => none)) = _
      have hr : ¬ (h.take (T1+u)).length < T1 := by rw [List.length_take]; omega
      rw [if_neg hr, List.take_take, min_eq_left (by omega : T1 ≤ T1+u),
        List.drop_take, List.map_take, Nat.add_sub_cancel_left]
    refine ⟨T1+k, by omega, ?_, ?_, ?_⟩
    · rw [hnext k hk]
      have hc := hactive 0 hpos
      simp only [Nat.add_zero] at hc
      rw [hc]
      rfl
    · exact congrArg (streamCount q.1) (hist_take_eq_hist (twoPhase d γ δ Z r w ord) ξ ω N (T1+k) hk).symm
    · intro v hv hlt hbad
      let u := v-T1
      have he : T1+u = v := by dsimp [u]; omega
      rw [← he, hnext u (by omega)] at hbad
      apply hfirst u (by omega)
      cases hx : seqStatus (tests (h.take T1)) (((h.drop T1).map Prod.snd).take u) with
      | inl i =>
        rw [hx] at hbad
        exact congrArg Sum.inl (Option.some.inj hbad)
      | inr b => rw [hx] at hbad; cases hbad
  · apply capped_time_eq_of_certificate _ _ _ _ _ _ hcap
    · intro t h1 ht
      rw [← heq t ht.le]
      exact hprev t h1 ht
    · rcases hend with hcap' | ⟨h1,hb⟩
      · exact Or.inl hcap'
      · exact Or.inr ⟨h1, heq n le_rfl ▸ hb⟩

end MetricMinTest.Supplement
end

/- ExactCleanupDomination -/
section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- The actual sample count is bounded pointwise by the screening horizon
plus one fresh-stream hitting time per actual cleanup start. -/
theorem twoPhase_sample_count_le_gated_streams {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (ξ : (twoPhase d γ δ Z r w ord).Ξ)
    (ω : ι → ℕ → ℝ) (N : ℕ) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hstop : (twoPhase d γ δ Z r w ord).next ξ ((twoPhase d γ δ Z r w ord).hist ξ ω N) = none) :
  let _h := (twoPhase d γ δ Z r w ord).hist ξ ω N
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let _stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let _survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, _stat z h t < L'))
  let _tests : List (ι × ℝ) → List (ι × ℝ × ℝ × ℝ × ℕ) := fun h =>
    (_survivors h).map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log ((_survivors h).length : ℝ))⌉₊))
  ((twoPhase d γ δ Z r w ord).stopTime ξ ω : ℝ≥0∞) ≤
    (T1 : ℝ≥0∞) + ∑' i : ι × ℕ, if cleanupGate (twoPhase d γ δ Z r w ord) ξ ω i.1 T1 i.2
      then (oneStreamTime (γ-r) r L' (fun t => ω i.1 (i.2+t)) : ℝ≥0∞) else 0 := by
  intro h L' T1 stat survivors tests
  have hclock := twoPhase_stopTime_le_screen_plus_consumed d γ δ Z r w ord ξ ω N hstop
  change (if h.length < T1 then some (ξ h.length) else
    (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    = none at hstop
  have hh : ¬ h.length < T1 := by
    intro ht
    rw [if_pos ht] at hstop
    cases hstop
  rw [if_neg hh] at hstop
  have hterm : ∃ b, seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) = Sum.inr b := by
    cases he : seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd) with
    | inl j => rw [he] at hstop; cases hstop
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := hterm
  have htestnd : ((tests (h.take T1)).map Prod.fst).Nodup := by
    change ((survivors (h.take T1)).map _).map Prod.fst |>.Nodup
    rw [List.map_map]
    change ((survivors (h.take T1)).map id).Nodup
    rw [List.map_id]
    exact hnd.filter _
  have hcaps : ∀ q ∈ tests (h.take T1), 0 < q.2.2.2.2 := by
    intro q hq
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hq
    subst q
    change 0 < ⌈32 * ((γ-r)^2)⁻¹ * (L' + Real.log ((survivors (h.take T1)).length : ℝ))⌉₊
    apply Nat.ceil_pos.mpr
    have hL : 0 < L' := Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
    have hLen : 1 ≤ ((survivors (h.take T1)).length : ℝ) := by
      exact_mod_cast List.length_pos_of_mem hz
    have hln := Real.log_nonneg hLen
    have hη : 0 < γ-r := sub_pos.mpr hγ
    positivity
  obtain ⟨tr,htr,hcost,hpieces⟩ := seqConsumed_certified_trace _ _ b hb htestnd hcaps
  let key (p : Test ι × ℕ × ℕ) : ι × ℕ := (p.1.1,streamCount p.1.1 (h.take (T1+p.2.1)))
  let f (i : ι × ℕ) : ℝ≥0∞ := if cleanupGate (twoPhase d γ δ Z r w ord) ξ ω i.1 T1 i.2
      then (oneStreamTime (γ-r) r L' (fun t => ω i.1 (i.2+t)) : ℝ≥0∞) else 0
  have hle (p : Test ι × ℕ × ℕ) (hp : p ∈ tr) : (p.2.2 : ℝ≥0∞) ≤ f (key p) := by
    have hpiece := hpieces p hp
    obtain ⟨hg,hmin⟩ := twoPhase_cleanup_piece_on_tape d γ δ Z r w ord ξ ω N p.1
      p.2.1 p.2.2 hpiece
    have hq : p.1 ∈ tests (h.take T1) := hpiece.1
    obtain ⟨z,hz,hqeq⟩ := List.mem_map.mp hq
    rw [show f (key p) = (oneStreamTime (γ-r) r L' (fun t => ω p.1.1 ((key p).2+t)) : ℝ≥0∞)
      by exact if_pos hg]
    have hb' : (p.2.2 : ℕ∞) ≤ oneStreamTime p.1.2.2.1 p.1.2.1 p.1.2.2.2.1
      (fun t => ω p.1.1 ((key p).2+t)) := hmin.symm.le.trans (min_le_right _ _)
    have ha : p.1.2.2.1 = γ-r := congrArg (fun q : Test ι => q.2.2.1) hqeq.symm
    have hr : p.1.2.1 = r := congrArg (fun q : Test ι => q.2.1) hqeq.symm
    have hβ : p.1.2.2.2.1 = L' := congrArg (fun q : Test ι => q.2.2.2.1) hqeq.symm
    rw [ha,hr,hβ] at hb'
    exact ENat.toENNReal_mono hb'
  have hu : (tr.map key).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [List.map_map]
    change (tr.map (fun p => p.1.1)).Nodup
    exact htr
  have hsum : ((seqConsumed (tests (h.take T1)) ((h.drop T1).map Prod.snd) : ℕ) : ℝ≥0∞) ≤
      ∑' i, f i := by
    rw [← hcost, Nat.cast_list_sum, List.map_map]
    calc
      _ ≤ (tr.map (fun p => f (key p))).sum := List.sum_le_sum (fun p hp => hle p hp)
      _ = ∑ i ∈ (tr.map key).toFinset, f i := by
        calc
          _ = ((tr.map key).map f).sum := by rw [List.map_map]; rfl
          _ = _ := (List.sum_toFinset f hu).symm
      _ ≤ _ := ENNReal.sum_le_tsum _
  have ht := ENat.toENNReal_mono hclock
  push_cast at ht
  exact ht.trans (add_le_add_right hsum _)

end MetricMinTest.Supplement
end

/- ExactCleanupExpected -/
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

open Classical in
/-- Expected samples are bounded by the screening horizon plus the product
of the uniform single-stream mean bound and expected survivor count. -/
theorem twoPhase_sample_bound_from_single_stream_and_survivors {ι : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (hnd : ord.Nodup) (hγ : r < γ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (seed : Measure (ℕ → ι)) [IsProbabilityMeasure seed] (D B : ℝ≥0∞) :
  let T := twoPhase d γ δ Z r w ord
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let σ := Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => ν j))
  let μ := seed.prod σ
  (∀ j ∈ Z, (∫⁻ xs, (oneStreamTime (γ-r) r L' xs : ℝ≥0∞)
    ∂(Measure.infinitePi (fun _ : ℕ => ν j))) ≤ D) →
  (∫⁻ p : (ℕ → ι) × Tape ι, ((survivors (T.hist p.1 p.2 T1)).length : ℝ≥0∞) ∂μ) ≤ B →
  (∫⁻ p : (ℕ → ι) × Tape ι, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂μ) ≤ (T1 : ℝ≥0∞) + D*B := by
  intro T L' T1 stat survivors σ μ hmean hB
  let Ω := (ℕ → ι) × Tape ι
  let f (i : ι × ℕ) (p : Ω) : ℝ≥0∞ :=
    (oneStreamTime (γ-r) r L' (fun t => p.2 i.1 (i.2+t)) : ℝ≥0∞)
  let G (i : ι × ℕ) : Set Ω := {p | cleanupGate T p.1 p.2 i.1 T1 i.2}
  let S (p : Ω) : Finset ι := (survivors (T.hist p.1 p.2 T1)).toFinset
  let g (i : ι × ℕ) := (G i).indicator (f i)
  have hg (i : ι × ℕ) : MeasurableSet (G i) := twoPhase_cleanupGate_measurable d γ δ Z r w ord i.1 T1 i.2
  have hf (i : ι × ℕ) : Measurable (f i) := by
    let shift : Tape ι → (ℕ → ℝ) := fun ω t => ω i.1 (i.2+t)
    have hshift : Measurable shift := measurable_pi_lambda _
      (fun t => (measurable_pi_apply (i.2+t)).comp (measurable_pi_apply i.1))
    exact (oneStreamTime_measurable (γ-r) r L').comp (hshift.comp measurable_snd)
  have hmem (z m) (p : Ω) (h : p ∈ G (z,m)) : z ∈ S p :=
    List.mem_toFinset.mpr (twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 z m h)
  have hu (z m n) (p : Ω) (hm : p ∈ G (z,m)) (hn : p ∈ G (z,n)) : m = n :=
    cleanupGate_offset_unique T p.1 p.2 z T1 m n hm hn
  have hSc : (∑' i, μ (G i)) ≤ B := by
    refine (sum_gate_measures_le_expected_survivors μ S G hg hmem hu).trans ?_
    have he (p : Ω) : (S p).card = (survivors (T.hist p.1 p.2 T1)).length :=
      List.toFinset_card_of_nodup (hnd.filter _)
    simpa only [he] using hB
  have hpart (i : ι × ℕ) : (∫⁻ p, g i p ∂μ) ≤ D * μ (G i) := by
    have hidentity :
        (∫⁻ p, g i p ∂μ) = μ (G i) * (∫⁻ xs, (oneStreamTime (γ-r) r L' xs : ℝ≥0∞)
            ∂(Measure.infinitePi (fun _ : ℕ => ν i.1))) :=
      twoPhase_gated_stream_mean d γ δ Z r w ord i.1 T1 i.2 ν seed
        (fun xs => (oneStreamTime (γ-r) r L' xs : ℝ≥0∞)) (oneStreamTime_measurable (γ-r) r L')
    rw [hidentity]
    by_cases hem : (G i).Nonempty
    · obtain ⟨p,hp⟩ := hem
      have hm := twoPhase_gated_label_is_survivor d γ δ Z r w ord p.1 p.2 i.1 i.2 hp
      change i.1 ∈ ord.filter _ at hm
      have hz : i.1 ∈ Z := (of_decide_eq_true (List.mem_filter.mp hm).2 :
        i.1 ∈ Z ∧ ∀ t ≤ T1, stat i.1 (T.hist p.1 p.2 T1) t < L').1
      rw [mul_comm (μ (G i))]
      exact mul_le_mul' (hmean i.1 hz) le_rfl
    · have he : G i = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
      simp [he]
  have hdom (p : Ω) : (T.stopTime p.1 p.2 : ℝ≥0∞) ≤ (T1 : ℝ≥0∞) + ∑' i, g i p := by
    have hex : ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none := by
      by_contra ht
      apply twoPhase_stops_on_every_input d γ δ Z r w ord p.1 p.2
      change T.stopTime p.1 p.2 = ⊤
      unfold Tester.stopTime
      apply top_unique
      exact le_iInf (fun n => le_iInf (fun hn => (ht ⟨n,hn⟩).elim))
    obtain ⟨N,hstop⟩ := hex
    exact twoPhase_sample_count_le_gated_streams d γ δ Z r w ord p.1 p.2 N hnd hγ hδ hstop
  calc
    _ ≤ ∫⁻ p : Ω, (T1 : ℝ≥0∞) + (∑' i, g i p) ∂μ := lintegral_mono hdom
    _ = (T1 : ℝ≥0∞) + ∑' i, (∫⁻ p, g i p ∂μ) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      rw [lintegral_tsum (fun i => ((hf i).indicator (hg i)).aemeasurable)]
    _ ≤ (T1 : ℝ≥0∞) + ∑' i, D * μ (G i) := add_le_add_right (ENNReal.tsum_le_tsum hpart) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact add_le_add_right (mul_le_mul' le_rfl hSc) _

end MetricMinTest.Supplement
end

/- ExactScreenScoreMeasurable -/
section
open MeasureTheory
open scoped BigOperators

namespace MetricMinTest.Supplement

theorem measurable_countable_switch {Ω I Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace Y]
    [Countable I] [MeasurableSingletonClass I] (i : Ω → I) (hi : Measurable i)
    (F : I → Ω → Y) (hF : ∀ j, Measurable (F j)) :
    Measurable (fun x => F (i x) x) := by
  intro B hB
  have he : (fun x => F (i x) x) ⁻¹' B = ⋃ j, (i ⁻¹' {j}) ∩ ((F j) ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨i x,rfl,hx⟩,fun ⟨j,hj,hx⟩ => hj ▸ hx⟩
  rw [he]
  exact MeasurableSet.iUnion (fun j => (hi (measurableSet_singleton j)).inter (hF j hB))

theorem screenStat_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (t : ℕ) :
    Measurable (fun p : (ℕ → ι) × Tape ι => screenStat d γ r z p.1 p.2 t) := by
  classical
  let Ω := (ℕ → ι) × Tape ι
  unfold screenStat
  apply Finset.measurable_sum
  intro s _
  let preDraws : Ω → Fin (s+1) → ι := fun p j => p.1 j
  have hprefix : Measurable preDraws := measurable_pi_lambda _ (fun j =>
    (measurable_pi_apply (j : ℕ)).comp measurable_fst)
  let current (v : Fin (s+1) → ι) := v ⟨s, Nat.lt_succ_self _⟩
  let count (v : Fin (s+1) → ι) :=
    ((Finset.range s).attach.filter (fun k =>
      v ⟨k.1, (Finset.mem_range.mp k.2).trans (Nat.lt_succ_self s)⟩ = current v)).card
  let F (v : Fin (s+1) → ι) (p : Ω) :=
    max (γ-r-d z (current v)) 0 * (p.2 (current v) (count v) - r - d z (current v)) -
    (max (γ-r-d z (current v)) 0)^2 / 2
  have hF (v) : Measurable (F v) := by
    have hv : Measurable (fun ω : Tape ι => ω (current v) (count v)) :=
      (measurable_pi_apply (count v)).comp (measurable_pi_apply (current v))
    have ho : Measurable (fun p : Ω => p.2 (current v) (count v)) := hv.comp measurable_snd
    exact (measurable_const.mul (ho.sub_const r |>.sub_const _)).sub_const _
  have he (p : Ω) : screenObs p.1 p.2 s = p.2 (current (preDraws p)) (count (preDraws p)) := by
    unfold screenObs current count preDraws
    congr 1
    rw [Finset.card_filter, Finset.card_filter]
    apply congrArg (p.2 (p.1 s))
    change (∑ i ∈ Finset.range s, if p.1 i = p.1 s then 1 else 0) =
      ∑ i ∈ (Finset.range s).attach, (fun k : ℕ => if p.1 k = p.1 s then 1 else 0) i.1
    exact (Finset.sum_attach _ _).symm
  have hscore := measurable_countable_switch preDraws hprefix F hF
  change Measurable (fun p : Ω => max (γ-r-d z (p.1 s)) 0 *
    (screenObs p.1 p.2 s-r-d z (p.1 s)) - (max (γ-r-d z (p.1 s)) 0)^2/2)
  simpa only [he, F,current,preDraws] using hscore

end MetricMinTest.Supplement
end

/- ExactCostFromPaper -/
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- The expected sample bound with the paper's constants, under the exact
single-stream mean and exponential-moment screening inputs. -/
theorem twoPhase_cost_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (hZ : Z.Nonempty)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hη : γ-r ∈ Set.Ioc (0 : ℝ) (1/4))
    (hH : 0 < regionWorkload d γ Z r)
    (hHη : 1 ≤ regionWorkload d γ Z r * (γ-r)^2)
    (hρ : 1 ≤ regionRatio d γ Z r)
    (P : Instance ι) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i) :
  let T := twoPhase d γ δ Z r w ord
  let H := regionWorkload d γ Z r
  let ρ := regionRatio d γ Z r
  let η := γ-r
  let L := Real.log (1/δ)
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let stat : ι → List (ι × ℝ) → ℕ → ℝ := fun z h t =>
    ((h.take t).map (fun p => max (γ - r - d z p.1) 0 * (p.2 - r - d z p.1) -
      (max (γ - r - d z p.1) 0) ^ 2 / 2)).sum
  let survivors : List (ι × ℝ) → List ι := fun h =>
    ord.filter (fun z => decide (z ∈ Z ∧ ∀ t ≤ T1, stat z h t < L'))
  let μ := T.μξ.prod (streamLaw P)
  (∀ j ∈ Z, (∫⁻ xs, (oneStreamTime η r L' xs : ℝ≥0∞)
    ∂(Measure.infinitePi (fun _ : ℕ => P.law j))) ≤ ENNReal.ofReal (2*(L'+η)/η^2)) →
  (∀ j ∈ Z, (∫⁻ p : (ℕ → ι) × Tape ι, ENNReal.ofReal (Real.exp (-(screenStat d γ r j p.1 p.2 T1)/2))
      ∂μ) ≤ ENNReal.ofReal (Real.exp (-(T1 : ℝ)/(16*H)))) →
  (∫⁻ p : (ℕ → ι) × Tape ι, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂μ) ≤
    ENNReal.ofReal (H * (15*L + 16*Real.log ρ + 1)) := by
  intro T H ρ η L L' T1 stat survivors μ hA hB
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w hw hW
  let seed := Measure.infinitePi (fun _ : ℕ => drawLaw w)
  let Ω := (ℕ → ι) × Tape ι
  let G (j : ι) : Set Ω := {p | screenStat d γ r j p.1 p.2 T1 < L'}
  have hm (j : ι) : MeasurableSet (G j) := measurableSet_lt
    (screenStat_measurable d γ r j T1) measurable_const
  have hX : (8*L'+16*Real.log ρ)*H ≤ (T1 : ℝ) := Nat.le_ceil _
  have hp (j) (hj : j ∈ Z) : μ (G j) ≤ ENNReal.ofReal ρ⁻¹ :=
    screen_survival_of_moment μ (fun p : Ω => screenStat d γ r j p.1 p.2 T1)
      (screenStat_measurable d γ r j T1) L' H ρ hH (by change 0 < regionRatio d γ Z r; linarith)
      T1 hX (hB j hj)
  have hc : (∫⁻ p : Ω, ((survivors (T.hist p.1 p.2 T1)).length : ℝ≥0∞) ∂μ)
      ≤ ENNReal.ofReal (H*η^2) := by
    refine (lintegral_mono ?_).trans (expected_survivors_le_workload μ Z G H η hH hη.1 hZ
      (fun j _ => hm j) (fun j hj => hp j hj))
    intro p
    have hnd' : (survivors (T.hist p.1 p.2 T1)).Nodup := hnd.filter _
    have hsub : (survivors (T.hist p.1 p.2 T1)).toFinset ⊆ Z.filter (fun j => p ∈ G j) := by
      intro j hj
      have hh := List.mem_toFinset.mp hj
      change j ∈ ord.filter _ at hh
      obtain ⟨hjZ,ht⟩ := (of_decide_eq_true (List.mem_filter.mp hh).2 :
        j ∈ Z ∧ ∀ t ≤ T1, stat j (T.hist p.1 p.2 T1) t < L')
      refine Finset.mem_filter.mpr ⟨hjZ,?_⟩
      change screenStat d γ r j p.1 p.2 T1 < L'
      have hs := ht T1 le_rfl
      change ((((T.hist p.1 p.2 T1).take T1).map _).sum) < L' at hs
      rw [screen_history_eq_stat d γ δ Z r w ord p.1 p.2 j T1 le_rfl] at hs
      exact hs
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd'] at hle
    change ((survivors (T.hist p.1 p.2 T1)).length : ℝ≥0∞) ≤
      ((Z.filter (fun j => p ∈ G j)).card : ℝ≥0∞)
    exact_mod_cast hle
  have Hcalc := twoPhase_sample_bound_from_single_stream_and_survivors d γ δ Z r w ord hnd
    (sub_pos.mp hη.1) hδ P.law seed (ENNReal.ofReal (2*(L'+η)/η^2))
    (ENNReal.ofReal (H*η^2)) hA hc
  change _ ≤ _ at Hcalc
  refine Hcalc.trans ?_
  have hLpos : 0 < L' := Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hDpos : 0 ≤ 2*(L'+η)/η^2 := by have := hη.1; positivity
  have hbudget : (T1 : ℝ) ≤ (8*L'+16*Real.log ρ)*H+1 := by
    apply (Nat.ceil_lt_add_one ?_).le
    have hr := Real.log_nonneg hρ
    positivity
  have hL' : L' = L + Real.log 2 := by
    change Real.log (2/δ) = Real.log (1/δ) + Real.log 2
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hδ.1.ne',
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hδ.1.ne', Real.log_one]
    ring
  have hL : 2*Real.log 2 ≤ L := by
    change 2*Real.log 2 ≤ Real.log (1/δ)
    have he := Real.log_pow (2 : ℝ) (2 : ℕ)
    norm_num at he
    rw [← he]
    apply Real.log_le_log (by norm_num)
    exact (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])
  have hid : (2*(L'+η)/η^2)*(H*η^2) = 2*(L'+η)*H := by
    have hn : η^2 ≠ 0 := pow_ne_zero _ hη.1.ne'
    calc
      _ = (2*(L'+η))*(η^2)⁻¹*(H*η^2) := by rw [div_eq_mul_inv]
      _ = (2*(L'+η)*H)*((η^2)⁻¹*η^2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hn, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hDpos, hid,
    ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by have := hη.1; positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    have h := screening_cleanup_cost_constants H η L L' (Real.log ρ) hH hη hHη hL hL'
    linarith)

end MetricMinTest.Supplement
end

/- ExactWorkloadGeometry -/
section
open scoped BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- The diagonal allocation is feasible, and any feasible allocation must
afford at least one centre. These are the workload inequalities used by the
cost calculation. -/
theorem regionWorkload_cost_conditions {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ r : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) (hη : r < γ)
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j) :
    0 < regionWorkload d γ Z r ∧ 1 ≤ regionWorkload d γ Z r * (γ-r)^2 ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  have hs : 0 < η^2 := by positivity
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
    ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (η-d z j) 0)^2}
  let H := sInf R
  let v (j : ι) := if j ∈ Z then (η^2)⁻¹ else 0
  have hv (j) : 0 ≤ v j := by unfold v; split <;> positivity
  have hvs : ∑ j, v j = (Z.card : ℝ)*(η^2)⁻¹ := by
    unfold v
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hfeas : (Z.card : ℝ)*(η^2)⁻¹ ∈ R := by
    refine ⟨v,hv,hvs,fun z hz => ?_⟩
    have hterm : v z * (max (η-d z z) 0)^2 = 1 := by
      rw [hdiag, sub_zero, max_eq_left he.le]
      dsimp [v]
      rw [if_pos hz]
      exact inv_mul_cancel₀ hs.ne'
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => v j * (max (η-d z j) 0)^2)
      (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (Finset.mem_univ z)
  have hlo : ∀ W ∈ R, (η^2)⁻¹ ≤ W := by
    rintro W ⟨w,hw,hwW,hf⟩
    obtain ⟨z,hz⟩ := hZ
    have hsum : (∑ j, w j * (max (η-d z j) 0)^2) ≤ W*η^2 := by
      rw [← hwW, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh : max (η-d z j) 0 ≤ η := max_le (by linarith [hnonneg z j]) he.le
      exact pow_le_pow_left₀ (le_max_right _ _) hh 2
    simpa only [one_div] using (div_le_iff₀ hs).mpr ((hf z hz).trans hsum)
  have Hmin : (η^2)⁻¹ ≤ H := le_csInf ⟨_,hfeas⟩ hlo
  have Hmax : H ≤ (Z.card : ℝ)*(η^2)⁻¹ := csInf_le ⟨_,hlo⟩ hfeas
  have Hpos : 0 < H := (inv_pos.mpr hs).trans_le Hmin
  change 0 < H ∧ 1 ≤ H*η^2 ∧ 1 ≤ (Z.card : ℝ)*(η^2)⁻¹/H
  refine ⟨Hpos,(div_le_iff₀ hs).mp (by simpa only [one_div] using Hmin), (le_div_iff₀ Hpos).mpr ?_⟩
  simpa only [one_mul] using Hmax

end MetricMinTest.Supplement
end

/- ExactTwoPhaseSummary -/
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- All two-phase correctness and cost clauses, with the original single-stage
bounds stated as inputs rather than imported by name. -/
theorem twoPhase_valid_and_cost_of_single_stage_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) (ord : List ι)
    (hord : ∀ j, j ∈ ord) (hnd : ord.Nodup) (hC : IsRCover d Z r)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) (hη : γ-r ∈ Set.Ioc (0 : ℝ) (1/4))
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i,w i)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hB : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))
      {p | (Real.log (2 / δ) : EReal) ≤ ⨆ t : ℕ, ((screenStat d γ r j p.1 p.2 t : ℝ) : EReal)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₀ : ∀ (P : Instance ι), InClass d P → ∀ j ∈ Z, P.mean j < r →
      ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => P.law j)
      {xs | oneStreamTime (γ-r) r (Real.log (2/δ)) xs ≤ (N : ℕ∞)}
      ≤ ENNReal.ofReal (Real.exp (-Real.log (2/δ))))
    (hA₁ : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z, γ ≤ P.mean j →
      ∀ (ε : ℝ) (N : ℕ), 0 < ε →
      max (4*Real.log (2/δ)) (32*Real.log (1/ε)) ≤ (N : ℝ)*(γ-r)^2 →
      Measure.infinitePi (fun _ : ℕ => P.law j)
        {xs | (N : ℕ∞) < oneStreamTime (γ-r) r (Real.log (2/δ)) xs} ≤ ENNReal.ofReal ε) 
    (hAmean : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z,
      (∫⁻ xs, (oneStreamTime (γ-r) r (Real.log (2/δ)) xs : ℝ≥0∞)
        ∂(Measure.infinitePi (fun _ : ℕ => P.law j))) ≤
        ENNReal.ofReal (2*(Real.log (2/δ)+(γ-r))/(γ-r)^2))
    (hBmean : ∀ (P : Instance ι), IsPositive d γ P → ∀ j ∈ Z,
      let H := regionWorkload d γ Z r
      let T1 : ℕ := ⌈(8 * Real.log (2/δ) + 16 * Real.log (regionRatio d γ Z r))*H⌉₊
      ((∫⁻ p : (ℕ → ι) × Tape ι, ENNReal.ofReal (Real.exp (-(screenStat d γ r j p.1 p.2 T1)/2))
          ∂((Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P))) ≤
        ENNReal.ofReal (Real.exp (-(T1 : ℝ)/(16*H))))) :
    let T := twoPhase d γ δ Z r w ord
    T.IsValid d γ δ ∧
    ∀ P : Instance ι, IsPositive d γ P →
      (∫⁻ p : (ℕ → ι) × Tape ι, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))) ≤
        ENNReal.ofReal (regionWorkload d γ Z r *
          (15*Real.log (1/δ) + 16*Real.log (regionRatio d γ Z r) + 1)) := by
  intro T
  have hγ : r < γ := sub_pos.mp hη.1
  obtain ⟨hH,hHη,hρ⟩ := regionWorkload_cost_conditions d γ r Z hC.1 hγ hdiag hnonneg
  exact ⟨twoPhase_valid_of_single_stage_bounds d γ δ Z r w ord hord hnd hC hδ hγ hw hW hf hB hA₀ hA₁,
    fun P hp => twoPhase_cost_of_single_stage_bounds d γ δ Z r w ord hord hnd hC.1 hδ hη hH hHη hρ
      P hw hW (hAmean P hp) (hBmean P hp)⟩

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory MetricMinTest MetricMinTest.Supplement
open scoped ENNReal BigOperators

private theorem metric_iid_one_stream_bounds {ι : Type} (P : Instance ι) (j : ι)
    (a η β : ℝ) (ha : 0 ≤ a) (hη : 0 < η) (hβ : 0 < β) :
    let μ := Measure.infinitePi (fun _ : ℕ => P.law j)
    (P.mean j ≤ a → ∀ N : ℕ,
      μ {xs | oneStreamTime η a β xs ≤ (N : ℕ∞)} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a+η ≤ P.mean j → ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      max (4*β) (32*Real.log (1/ε)) ≤ (N : ℝ)*η^2 →
      μ {xs | (N : ℕ∞) < oneStreamTime η a β xs} ≤ ENNReal.ofReal ε) ∧
    (a+η ≤ P.mean j →
      (∫⁻ xs, (oneStreamTime η a β xs : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (2*(β+η)/η^2)) := by
  intro μ
  let X (t : ℕ) (xs : ℕ → ℝ) := xs t
  have hm (t : ℕ) : Measurable (X t) := measurable_pi_apply t
  have hmap (t : ℕ) : μ.map (X t) = P.law j := Measure.infinitePi_map_eval _ t
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P.law j) (X := fun _ x => x) (fun _ => measurable_id)
  have hX (t : ℕ) : ∀ᵐ xs ∂μ, X t xs ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    change μ ((X t) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply (hm t) measurableSet_Icc.compl,hmap]
    exact P.support j
  have hmean (t : ℕ) : ∫ xs, X t xs ∂μ = P.mean j := by
    have hh := integral_map (μ := μ) (hm t).aemeasurable
      (f := fun x : ℝ => x) (measurable_id.aestronglyMeasurable)
    rw [hmap] at hh
    exact hh.symm
  have h := lemma_A_1 μ X hm hind hX (P.mean j) hmean a η β ha hη hβ
  refine ⟨?_,?_,?_⟩
  · intro hn N
    exact h.1 hn N
  · intro hp N ε he hc
    exact h.2.1 hp N ε he hc
  · intro hp
    let tf (xs : ℕ → ℝ) : ℝ≥0∞ := (oneStreamTime η a β xs : ℝ≥0∞)
    let f (n : ℕ) (xs : ℕ → ℝ) : ℝ≥0∞ := min (tf xs) (n : ℝ≥0∞)
    have hfm (n : ℕ) : Measurable (f n) := (oneStreamTime_measurable η a β).min measurable_const
    have hmono : Monotone f := fun _ _ hab _ => min_le_min le_rfl (by exact_mod_cast hab)
    have he (xs) : tf xs = ⨆ n, f n xs := by
      change tf xs = ⨆ n : ℕ, tf xs ⊓ (n : ℝ≥0∞)
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    change (∫⁻ xs, tf xs ∂μ) ≤ _
    simp_rw [he]
    rw [lintegral_iSup hfm hmono]
    apply iSup_le
    intro N
    have heq (xs) : f N xs =
        ((min (oneStreamTime η a β xs) (N : ℕ∞) : ℕ∞) : ℝ≥0∞) := by
      change min (tf xs) (N : ℝ≥0∞) = _
      by_cases hh : oneStreamTime η a β xs ≤ (N : ℕ∞)
      · rw [min_eq_left hh, min_eq_left]
        exact ENat.toENNReal_mono hh
      · have hk := le_of_not_ge hh
        rw [min_eq_right hk, min_eq_right]
        · rfl
        · exact ENat.toENNReal_mono hk
    simp_rw [heq]
    exact h.2.2.1 hp N

theorem solution {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (r : ℝ) (hr0 : 0 ≤ r)
    (hrγ : r < γ) (Z : Finset ι) (hZ : IsRCover d Z r) (w : ι → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hwmass : ∑ j, w j = regionWorkload d γ Z r)
    (hwfeas : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ - r - d z j) 0) ^ 2)
    (ord : List ι) (hnodup : ord.Nodup) (hall : ∀ z, z ∈ ord) :
    (twoPhase d γ δ Z r w ord).IsValid d γ δ ∧
    (∀ ξ ω, (twoPhase d γ δ Z r w ord).stopTime ξ ω ≠ ⊤) ∧
    (⨆ (P : Instance ι) (_ : IsPositive d γ P),
      ∫⁻ p, (((twoPhase d γ δ Z r w ord).stopTime p.1 p.2 : ℕ∞) : ENNReal)
        ∂((twoPhase d γ δ Z r w ord).μξ.prod (streamLaw P))) ≤
      ENNReal.ofReal (regionWorkload d γ Z r *
        (16 * Real.log (regionRatio d γ Z r) + 15 * Real.log (1 / δ) + 1)) := by
  have hη : γ-r ∈ Set.Ioc (0 : ℝ) (1/4) := ⟨sub_pos.mpr hrγ,by linarith [hγ.2]⟩
  have hnonneg (i j : ι) : 0 ≤ d i j := by
    have ht := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at ht
    linarith
  obtain ⟨j,hj⟩ := hZ.1
  have hwpos : 0 < ∑ j,w j := workload_allocation_positive w _ hw0 (hwfeas j hj)
  have hβ : 0 < Real.log (2/δ) :=
    Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hA (P : Instance ι) (k : ι) :=
    metric_iid_one_stream_bounds P k r (γ-r) (Real.log (2/δ)) hr0 hη.1 hβ
  have hB (P : Instance ι) (hP : InClass d P) (k : ι) (hk : k ∈ Z) :=
    lemma_B_1 d hd γ hγ P hP r ⟨hr0,hrγ⟩ k w hw0 hwpos (hwfeas k hk)
  have hμ (P : Instance ι) (k : ι) (hp : γ ≤ P.mean k) : r+(γ-r) ≤ P.mean k := by linarith
  obtain ⟨hv,hcost⟩ := twoPhase_valid_and_cost_of_single_stage_bounds d γ δ Z r w ord
    hall hnodup hZ hδ hη hd.1 hnonneg hw0 hwpos hwfeas
    (fun P hP k hk hkn => (hB P hP k hk).1 hkn _ hβ)
    (fun P _ k _ hkn => (hA P k).1 hkn.le)
    (fun P _ k _ hp ε N he hc => (hA P k).2.1 (hμ P k hp) N ε he hc)
    (fun P hP k _ => (hA P k).2.2 (hμ P k (hP.2 k)))
    (fun P hP k hk => by
      simpa only [hwmass] using (hB P hP.1 k hk).2 hP.2 _)
  refine ⟨hv, twoPhase_stops_on_every_input d γ δ Z r w ord, ?_⟩
  apply iSup_le
  intro P
  apply iSup_le
  intro hp
  rw [add_comm (16 * Real.log (regionRatio d γ Z r)) (15 * Real.log (1/δ))]
  exact hcost P hp

#print axioms solution
end
