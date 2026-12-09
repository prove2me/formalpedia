-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_D_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T22:46:59.084245+00:00
-- url     : https://prove2.me/submissions/8dde269a-7e84-4450-bd51-20ea2c9132ec

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
import Definitions.hex_3d.hex_9a.Def_MetricMinTest_Supplement_randBall
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
import Theorems.hex_3f.hex_d9.Thm_MetricMinTest_lemma_A_1
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_b4.hex_be.Def_MetricMinTest_Supplement_twoPhase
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

section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest

/-- Count the samples consumed from each arm at a fixed time in a trace. -/
def consumedVector {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) : ι → ℕ :=
  fun i => streamCount i h

/-- Read the remaining table after skipping the previously used samples. -/
def afterVector {ι : Type} (m : ι → ℕ) (ω : Tape ι) : Tape ι :=
  fun i t => ω i (m i + t)

/-- The entire trace only reads the coordinate prefixes described by its
consumption vector, even though its choices depend on past observations. -/
theorem hist_eq_of_vector_prefix_agree {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : Tape ι) (m : ι → ℕ) (n : ℕ)
    (hag : ∀ i t, t < m i → ω i t = ω' i t)
    (hbudget : ∀ i, consumedVector (T.hist ξ ω n) i ≤ m i) :
    T.hist ξ ω n = T.hist ξ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp (i : ι) : consumedVector (T.hist ξ ω n) i ≤ m i :=
      (hist_streamCount_mono T ξ ω i (Nat.le_succ n)).trans (hbudget i)
    have hh := ih hp
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none => simp only [Tester.hist, ← hh, hq]
    | some j =>
      have hj := hbudget j
      simp only [consumedVector, Tester.hist, hq, streamCount, List.countP_append,
        List.countP_cons, List.countP_nil, zero_add, decide_true, ↓reduceIte] at hj
      have hv : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) < m j := by omega
      simp only [Tester.hist, ← hh, hq, hag j _ hv]

theorem vector_gate_congr {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : Tape ι) (m : ι → ℕ) (n : ℕ) (Q : List (ι × ℝ) → Prop)
    (hag : ∀ i t, t < m i → ω i t = ω' i t) :
    (consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)) ↔
      (consumedVector (T.hist ξ ω' n) = m ∧ Q (T.hist ξ ω' n)) := by
  constructor
  · intro h
    have hh := hist_eq_of_vector_prefix_agree T ξ ω ω' m n hag (fun i => (congrFun h.1 i).le)
    simpa only [hh] using h
  · intro h
    have hh := hist_eq_of_vector_prefix_agree T ξ ω' ω m n
      (fun i t ht => (hag i t ht).symm) (fun i => (congrFun h.1 i).le)
    simpa only [hh] using h

theorem afterVector_measurable {ι : Type} (m : ι → ℕ) : Measurable (afterVector m) :=
  measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun t =>
    (measurable_pi_apply (m j+t)).comp (measurable_pi_apply j)))

end MetricMinTest

namespace MetricMinTest.Supplement

/-- A fixed offset for each stream leaves the whole iid table law unchanged. -/
theorem afterVector_map_streamLaw {ι : Type} (P : Instance ι) (m : ι → ℕ) :
    (streamLaw P).map (afterVector m) = streamLaw P := by
  change (Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => P.law j))).map
    (fun ω j t => ω j (m j+t)) =
      Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => P.law j))
  rw [Measure.infinitePi_map_pi _ (fun j => measurable_pi_lambda _
    (fun t => measurable_pi_apply (m j+t)))]
  congr 1
  funext j
  exact iid_tail_map (P.law j) (m j)

/-- Freeze the entire vector of consumed coordinates. On that event all the
unread streams form an independent fresh table, not just one selected stream. -/
theorem vector_gate_factor_on_tape {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (μ : Measure (Tape ι))
    (hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ)
    (m : ι → ℕ) (n : ℕ) (Q : List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hG : MeasurableSet {ω : Tape ι | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}) :
    let G : Set (Tape ι) := {ω | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}
    let C : Set (Tape ι) := afterVector m ⁻¹' E
    μ (G ∩ C) = μ G * μ C := by
  classical
  intro G C
  let R : Set (ι × ℕ) := {i | m i.1 ≤ i.2}
  let S := Rᶜ
  let fill (v : S → ℝ) (i : ι) (t : ℕ) := if h : (i,t) ∈ S then v ⟨(i,t),h⟩ else 0
  let suffix (v : R → ℝ) (i : ι) (t : ℕ) := v ⟨(i,m i+t),Nat.le_add_right _ _⟩
  let A : Set (S → ℝ) := fill ⁻¹' G
  let B : Set (R → ℝ) := suffix ⁻¹' E
  have hf : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro t
    by_cases h : (i,t) ∈ S
    · simpa only [fill,dif_pos h] using (measurable_pi_apply (⟨(i,t),h⟩ : S))
    · simp [fill,h]
  have hs : Measurable suffix := measurable_pi_lambda _ (fun _ =>
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
  have heG : G = (fun (ω : Tape ι) (i : S) => ω i.1.1 i.1.2) ⁻¹' A := by
    ext ω
    apply vector_gate_congr
    intro i t ht
    have h : (i,t) ∈ S := by change ¬ m i ≤ t; omega
    simp [fill,h]
  have heC : C = (fun (ω : Tape ι) (i : R) => ω i.1.1 i.1.2) ⁻¹' B := rfl
  rw [heG,heC]
  exact coordinate_blocks_event_product μ (fun (p : ι × ℕ) (ω : Tape ι) => ω p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hind
    S R disjoint_compl_left A B (hf hG) (hs hE)

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- After any fixed number of adaptive queries, the vector-shifted suffix
has the original product law, even jointly with an observed-history event.
The observation law is iid within each arm and independent across arms. -/
theorem adaptive_suffix_event_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (P : Instance ι) (n : ℕ)
    (Q : List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hG : ∀ m : ι → ℕ, MeasurableSet {ω : Tape ι |
      consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}) :
    let μ := streamLaw P
    μ {ω | Q (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} =
      μ {ω | Q (T.hist ξ ω n)} * μ E := by
  classical
  intro μ
  let G (m : ι → ℕ) : Set (Tape ι) :=
    {ω | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}
  let C (m : ι → ℕ) := afterVector m ⁻¹' E
  let D (m : ι → ℕ) := G m ∩ C m
  have heG : {ω : Tape ι | Q (T.hist ξ ω n)} = ⋃ m, G m := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.2 ⟨consumedVector (T.hist ξ ω n),rfl,h⟩
    · intro h
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
      exact hm.2
  have heD : {ω : Tape ι |
      Q (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} = ⋃ m, D m := by
    ext ω
    constructor
    · rintro ⟨hQ,hE'⟩
      exact Set.mem_iUnion.2 ⟨consumedVector (T.hist ξ ω n),⟨rfl,hQ⟩,hE'⟩
    · intro h
      obtain ⟨m,hm,hc⟩ := Set.mem_iUnion.mp h
      exact ⟨hm.2,hm.1.symm ▸ hc⟩
  have hd : Pairwise (Disjoint on G) := by
    intro m k hne
    exact Set.disjoint_left.mpr (fun ω hm hk => hne (hm.1.symm.trans hk.1))
  have hdD : Pairwise (Disjoint on D) := by
    intro m k hne
    exact (hd hne).mono Set.inter_subset_left Set.inter_subset_left
  have hD (m : ι → ℕ) : MeasurableSet (D m) :=
    (hG m).inter (afterVector_measurable m hE)
  have hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => P.law j)
      (fun _ _ => measurable_id)
  have hc (m : ι → ℕ) : μ (C m) = μ E := by
    change μ (afterVector m ⁻¹' E) = μ E
    rw [← Measure.map_apply (afterVector_measurable m) hE]
    exact congrArg (fun M : Measure (Tape ι) => M E) (afterVector_map_streamLaw P m)
  have hup (m : ι → ℕ) : μ (D m) = μ (G m) * μ E := by
    rw [← hc m]
    exact vector_gate_factor_on_tape T ξ μ hind m n Q E hE (hG m)
  rw [heG, heD, measure_iUnion hdD hD, measure_iUnion hd hG]
  simp_rw [hup]
  exact ENNReal.tsum_mul_right

end MetricMinTest.Supplement
end

section
open MeasureTheory

namespace MetricMinTest

/-- A trace with deterministic labels and sample addresses, supplied with
possibly random measurable observations. -/
def slottedTrace {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) : List (ι × ℝ) :=
  slots.map (fun p => (p.1,ω p.1 p.2))

theorem slottedTrace_length {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) :
    (slottedTrace ω slots).length = slots.length := by simp [slottedTrace]

theorem slottedTrace_take {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) (n : ℕ) :
    (slottedTrace ω slots).take n = slottedTrace ω (slots.take n) := by
  simp [slottedTrace, List.map_take]

theorem slottedTrace_drop {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) (n : ℕ) :
    (slottedTrace ω slots).drop n = slottedTrace ω (slots.drop n) := by
  simp [slottedTrace, List.map_drop]

/-- Next and accept are Borel when evaluated on a deterministic sequence of
sample addresses with arbitrary measurable inputs. This stronger property
also holds on the cropped histories visited by a padded repeated tester. -/
def Tester.HasBorelTrace {ι : Type} (T : Tester ι) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ξ : Ω → T.Ξ) (ω : Ω → Tape ι),
    Measurable ξ → Measurable ω → ∀ slots : List (ι × ℕ),
      (∀ q, MeasurableSet {p | T.next (ξ p) (slottedTrace (ω p) slots) = q}) ∧
        MeasurableSet {p | T.accept (ξ p) (slottedTrace (ω p) slots) = true}

theorem slottedTrace_obs_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ)) (start t : ℕ) :
    Measurable (fun x => (((slottedTrace (ω x) slots).drop start).map Prod.snd).getD t 0) := by
  simp only [slottedTrace, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_drop, Option.map_map, Function.comp_def]
  cases h : slots[start+t]? with
  | none => simpa only [h, Option.map_none, Option.getD_none] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  | some p => simpa only [h, Option.map_some, Option.getD_some] using measurable_slot ω hw p.1 p.2

theorem slottedTrace_score_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ)) (t : ℕ)
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (((slottedTrace (ω x) slots).take t).map (fun p => score p.1 p.2)).sum) := by
  simpa only [slottedTrace, ← List.map_take, List.map_map, Function.comp_def] using
    fixedSlot_sum_measurable ω hw (slots.take t) score hscore

end MetricMinTest

namespace MetricMinTest.Supplement

theorem twoPhase_hasBorelTrace {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    (twoPhase d γ δ Z r w ord).HasBorelTrace := by
  classical
  intro Ω _ ξ ω hmξ hmω slots
  let h (p : Ω) := slottedTrace (ω p) slots
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let H := slots.length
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
  have hh (p : Ω) : (h p).length = H := slottedTrace_length (ω p) slots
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
        exact slottedTrace_score_measurable ω hmω slots (min t T1) (score z)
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
        (slottedTrace_obs_measurable ω hmω slots T1) v
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < T1 then some (ξ p (h p).length)
      else (seqStatus (testsFor (survivors p)) (obs p)).elim some (fun _ => none)) = q}
    simp only [hh]
    by_cases hshort : H < T1
    · simp only [hshort, if_true]
      apply fibre_measurable_comp (fun p : Ω => ξ p H) some _ q
      intro j
      have hm : Measurable (fun p : Ω => ξ p H) := hmξ.eval
      change MeasurableSet ((fun p : Ω => ξ p H) ⁻¹' {j})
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


end MetricMinTest.Supplement
end

section
open scoped ENNReal BigOperators
open MeasureTheory

namespace MetricMinTest.Supplement

noncomputable def randBallProb {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (p : ι × ι) : ℝ := by
  classical
  exact if d p.1 p.2 < γ ∧ 0 < y p then min 1 (u * y p) else 0

noncomputable def randBallSelected {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (ord : List (ι × ι)) (ξ : ι × ι → Bool) : List (ι × ι) := by
  classical
  exact ord.filter (fun p => decide (ξ p = true ∧ 0 < randBallProb d γ u y p))

noncomputable def randBallTests {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (ord : List (ι × ι)) (ξ : ι × ι → Bool) : List (Test ι) :=
  let sel := randBallSelected d γ u y ord ξ
  sel.map (fun p => (p.1, d p.1 p.2, γ-d p.1 p.2, u,
    ⌈32 * ((γ-d p.1 p.2)^2)⁻¹ * (u+Real.log (sel.length : ℝ))⌉₊))

theorem randBall_next_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : ι × ι → Bool) (h : List (ι × ℝ)) :
    (randBall d γ u y ord).next ξ h =
    if randBallSelected d γ u y ord ξ = [] then none else
    (seqStatus (randBallTests d γ u y ord ξ) (h.map Prod.snd)).elim some (fun _ => none) := by
  classical
  rfl

theorem randBall_actual_budget {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι) :
    (randBall d γ u y ord).stopTime ξ ω ≤
      (testBudget (randBallTests d γ u y ord ξ) : ℕ∞) := by
  classical
  let T := randBall d γ u y ord
  let B := testBudget (randBallTests d γ u y ord ξ)
  by_contra! h
  have alive (n : ℕ) (hn : n ≤ B) : T.next ξ (T.hist ξ ω n) ≠ none := by
    intro he
    have hc : T.stopTime ξ ω ≤ (n : ℕ∞) := iInf_le_of_le n (iInf_le_of_le he le_rfl)
    exact (not_le_of_gt h) (hc.trans (by exact_mod_cast hn))
  have hl (n : ℕ) (hn : n ≤ B) : (T.hist ξ ω n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n ≤ B := (Nat.le_succ n).trans hn
      rw [Tester.hist]
      split
      · rename_i he
        exact (alive n hn' he).elim
      · simp [ih hn']
  obtain ⟨b,hb⟩ := seqStatus_terminal_of_budget (randBallTests d γ u y ord ξ)
    ((T.hist ξ ω B).map Prod.snd) (by rw [List.length_map, hl B le_rfl])
  apply alive B le_rfl
  change (randBall d γ u y ord).next ξ (T.hist ξ ω B) = none
  rw [randBall_next_exact d γ u y ord ξ (T.hist ξ ω B),hb]
  split <;> rfl

theorem randBall_stops_every_input {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι) :
    (randBall d γ u y ord).stopTime ξ ω ≠ ⊤ :=
  ((randBall_actual_budget d γ u y ord ξ ω).trans_lt (ENat.natCast_lt_top _)).ne

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- Independent truncated linear selection misses a unit-weight set with probability at most exp(-u). -/
theorem truncated_cover_miss_real {α : Type} (s : Finset α) (w : α → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (hw : ∀ a ∈ s, 0 ≤ w a) (hc : 1 ≤ ∑ a ∈ s, w a) :
    (∏ a ∈ s, (1 - min 1 (u*w a))) ≤ Real.exp (-u) := by
  classical
  by_cases hb : ∃ a ∈ s, 1 ≤ u*w a
  · obtain ⟨a, ha, hW⟩ := hb
    have hz : (∏ p ∈ s, (1-min 1 (u*w p))) = 0 :=
      Finset.prod_eq_zero ha (by rw [min_eq_left hW, sub_self])
    exact hz.le.trans (Real.exp_pos _).le
  · calc
      (∏ a ∈ s, (1-min 1 (u*w a))) ≤ ∏ a ∈ s, Real.exp (-(u*w a)) := by
        apply Finset.prod_le_prod
        · intro a ha
          linarith [min_le_left (1:ℝ) (u*w a)]
        · intro a ha
          have ha' : u*w a ≤ 1 := (lt_of_not_ge (fun h => hb ⟨a,ha,h⟩)).le
          rw [min_eq_right ha']
          linarith [Real.add_one_le_exp (-(u*w a))]
      _ = Real.exp (-(u * ∑ a ∈ s,w a)) := by
        rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr
        (neg_le_neg (by simpa using mul_le_mul_of_nonneg_left hc hu))

theorem randBall_prob_mem_unit {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (p : ι × ι) (hu : 0 ≤ u) :
    randBallProb d γ u y p ∈ Set.Icc (0:ℝ) 1 := by
  classical
  unfold randBallProb
  split
  · rename_i h
    exact ⟨le_min zero_le_one (mul_nonneg hu h.2.le),min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

noncomputable def randBallBitLaw (π : ℝ) : Measure Bool :=
  Real.toNNReal π • Measure.dirac true + Real.toNNReal (1-π) • Measure.dirac false

theorem randBallBitLaw_probability {π : ℝ} (h : π ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (randBallBitLaw π) := by
  constructor
  simp [randBallBitLaw, Measure.add_apply, Measure.smul_apply]
  change ENNReal.ofReal π + ENNReal.ofReal (1-π) = 1
  rw [
    ← ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2)]
  simp

theorem randBallBitLaw_false {π : ℝ} (h : π ∈ Set.Icc (0:ℝ) 1) :
    randBallBitLaw π {false} = ENNReal.ofReal (1-π) := by
  simp [randBallBitLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rfl

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- The probability of not selecting any positive-weight ball covering a fixed point. -/
theorem randBall_no_cover_has_small_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (hall : ∀ p, p ∈ ord) (hy : IsBallCover d γ y) (hu : 0 < u) (i : ι) :
    (randBall d γ u y ord).μξ {ξ | ∀ p ∈ randBallSelected d γ u y ord ξ,
      ¬ (d i p.1 ≤ d p.1 p.2)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  classical
  let s₀ : Finset (ι × ι) := Finset.univ.filter
    (fun p => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2)
  let s := s₀.filter (fun p => 0 < y p)
  have hc : 1 ≤ ∑ p ∈ s, y p := by
    have he : (∑ p ∈ s, y p) = ∑ p ∈ s₀, y p := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hn
      have hy0 : ¬ 0 < y a := fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩)
      exact le_antisymm (le_of_not_gt hy0) (hy.1 a)
    rw [he]
    exact hy.2 i
  have hc' (p : ι × ι) (hp : p ∈ s) :
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2 ∧ 0 < y p := by
    obtain ⟨h0,hp0⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp h0).2
    exact ⟨h1,h2,hp0⟩
  let π := randBallProb d γ u y
  let μ : (ι × ι) → Measure Bool := fun p => randBallBitLaw (π p)
  letI (p : ι × ι) : IsProbabilityMeasure (μ p) :=
    randBallBitLaw_probability (randBall_prob_mem_unit d γ u y p hu.le)
  change Measure.pi μ {ξ | ∀ p ∈ randBallSelected d γ u y ord ξ,
    ¬ (d i p.1 ≤ d p.1 p.2)} ≤ _
  refine (measure_mono (t := (s : Set (ι × ι)).pi (fun _ => ({false} : Set Bool))) ?_).trans ?_
  · intro ξ hξ p hp
    change ξ p ∈ ({false} : Set Bool)
    rw [Set.mem_singleton_iff]
    have hp' := hc' p hp
    cases hb : ξ p
    · rfl
    · exfalso
      have hpπ : 0 < π p := by
        dsimp [π,randBallProb]
        rw [if_pos ⟨hp'.1,hp'.2.2⟩]
        exact lt_min zero_lt_one (mul_pos hu hp'.2.2)
      have hsel : p ∈ randBallSelected d γ u y ord ξ := by
        unfold randBallSelected
        rw [List.mem_filter]
        exact ⟨hall p,decide_eq_true ⟨hb,hpπ⟩⟩
      exact hξ p hsel hp'.2.1
  · rw [Measure.pi_pi_finset]
    have he : (∏ p ∈ s, μ p ({false} : Set Bool)) =
        ENNReal.ofReal (∏ p ∈ s, (1-min 1 (u*y p))) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun p _ => sub_nonneg.mpr (min_le_left (1:ℝ) (u*y p)))]
      refine Finset.prod_congr rfl fun p hp => ?_
      have heπ : π p = min 1 (u*y p) := if_pos ⟨(hc' p hp).1,(hc' p hp).2.2⟩
      rw [show μ p = randBallBitLaw (π p) by rfl,
        randBallBitLaw_false (randBall_prob_mem_unit d γ u y p hu.le)]
      change ENNReal.ofReal (1-π p) = ENNReal.ofReal (1-min 1 (u*y p))
      rw [heπ]
    rw [he]
    exact ENNReal.ofReal_le_ofReal (truncated_cover_miss_real s y u hu.le (fun p _ => hy.1 p) hc)

end MetricMinTest.Supplement
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- False acceptance can be split into missing the relevant ball under private randomness
and error on the observation stream after selecting at least one such ball. -/
theorem finiteSeed_error_split {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure S) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bad : Set S) (hbad : MeasurableSet bad) (E : Set (S × Ω)) (hE : MeasurableSet E)
    (q e : ℝ≥0∞) (hb : μ bad ≤ e)
    (hgood : ∀ s ∉ bad, ν ((fun w => (s,w)) ⁻¹' E) ≤ q) :
    μ.prod ν E ≤ e+q := by
  let G := E ∩ (badᶜ ×ˢ (univ : Set Ω))
  have hG : MeasurableSet G := hE.inter (hbad.compl.prod MeasurableSet.univ)
  have he : E ⊆ (bad ×ˢ (univ : Set Ω)) ∪ G := by
    intro x hx
    by_cases h : x.1 ∈ bad
    · exact Or.inl ⟨h,Set.mem_univ _⟩
    · exact Or.inr ⟨hx,h,Set.mem_univ _⟩
  have hsplit := (measure_mono (μ:=μ.prod ν) he).trans (measure_union_le _ _)
  have hg : μ.prod ν G ≤ q := by
    rw [Measure.prod_apply hG]
    have hdom (s : S) : ν ((fun w : Ω => (s,w)) ⁻¹' G) ≤ q := by
      by_cases h : s ∈ bad
      · have hempty : ((fun w : Ω => (s,w)) ⁻¹' G) = ∅ := by
          ext w
          simp [G,h]
        simp [hempty]
      · exact (measure_mono (preimage_mono inter_subset_left)).trans (hgood s h)
    exact (lintegral_mono hdom).trans_eq (by simp)
  have hbad' : μ.prod ν (bad ×ˢ (univ : Set Ω)) ≤ e := by
    simpa [Measure.prod_prod] using hb
  exact hsplit.trans (add_le_add hbad' hg)

end MetricMinTest.Supplement
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_prob_le_cover_weight {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (p : ι × ι) (hu : 0 ≤ u) (hy : 0 ≤ y p) :
    randBallProb d γ u y p ≤ u*y p := by
  classical
  unfold randBallProb
  split
  · exact min_le_right _ _
  · exact mul_nonneg hu hy

theorem randBallBitLaw_true (π : ℝ) :
    randBallBitLaw π {true} = ENNReal.ofReal π := by
  simp [randBallBitLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rfl

theorem randBall_select_prob {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (hall : ∀ p, p ∈ ord) (hu : 0 ≤ u) (p : ι × ι) :
    (randBall d γ u y ord).μξ {ξ | p ∈ randBallSelected d γ u y ord ξ} =
      ENNReal.ofReal (randBallProb d γ u y p) := by
  classical
  let π := randBallProb d γ u y
  let μ : (ι × ι) → Measure Bool := fun p => randBallBitLaw (π p)
  letI (p : ι × ι) : IsProbabilityMeasure (μ p) :=
    randBallBitLaw_probability (randBall_prob_mem_unit d γ u y p hu)
  change Measure.pi μ ({ξ : (ι × ι) → Bool | p ∈ randBallSelected d γ u y ord ξ}) = _
  by_cases hp : 0 < π p
  · have he : {ξ | p ∈ randBallSelected d γ u y ord ξ} =
        (Function.eval p) ⁻¹' ({true} : Set Bool) := by
      ext ξ
      simp [randBallSelected, List.mem_filter, hall p, show 0 < randBallProb d γ u y p from hp]
    rw [he, ← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton _),
      Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    exact randBallBitLaw_true (π p)
  · have h0 : randBallProb d γ u y p = 0 :=
      le_antisymm (le_of_not_gt hp) (randBall_prob_mem_unit d γ u y p hu).1
    have he : {ξ | p ∈ randBallSelected d γ u y ord ξ} = ∅ := by
      ext ξ
      simp [randBallSelected, List.mem_filter, h0]
    rw [he, measure_empty, h0, ENNReal.ofReal_zero]

/-- Expected sum of inverse-square gaps selected by the private layer. -/
theorem randBall_selected_weight_mean {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (hall : ∀ p, p ∈ ord) (hy : IsBallCover d γ y) (hu : 0 ≤ u) :
    ∫⁻ ξ, (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      ({ξ' | p ∈ randBallSelected d γ u y ord ξ'} : Set ((ι × ι) → Bool)).indicator
        (fun _ => ENNReal.ofReal (((γ-d p.1 p.2)^2)⁻¹)) ξ)
      ∂(randBall d γ u y ord).μξ ≤ ENNReal.ofReal (u * ballCoverCost d γ y) := by
  classical
  let s := Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ)
  let Ξ := (ι × ι) → Bool
  let ν : Measure Ξ := (randBall d γ u y ord).μξ
  change ∫⁻ ξ : Ξ, (∑ p ∈ s,
    ({ξ' | p ∈ randBallSelected d γ u y ord ξ'} : Set Ξ).indicator
      (fun _ => ENNReal.ofReal (((γ-d p.1 p.2)^2)⁻¹)) ξ) ∂ν ≤ _
  let f (p : ι × ι) := ({ξ' | p ∈ randBallSelected d γ u y ord ξ'} : Set Ξ).indicator
    (fun _ => ENNReal.ofReal (((γ-d p.1 p.2)^2)⁻¹))
  have hs (p : ι × ι) : MeasurableSet ({ξ' | p ∈ randBallSelected d γ u y ord ξ'} : Set Ξ) := by
    have h : {ξ' | p ∈ randBallSelected d γ u y ord ξ'} =
      ((fun ξ : Ξ => ξ p) ⁻¹' ({true} : Set Bool)) ∩
        { ξ'' : Ξ | 0 < randBallProb d γ u y p} := by
      ext ξ
      change p ∈ randBallSelected d γ u y ord ξ ↔ ξ p = true ∧ 0 < randBallProb d γ u y p
      simp [randBallSelected, List.mem_filter, hall p, Set.mem_setOf_eq]
    rw [h]
    exact ((measurable_pi_apply p) (measurableSet_singleton _)).inter (MeasurableSet.const _)
  have hm (p : ι × ι) : Measurable (f p) := measurable_const.indicator (hs p)
  change ∫⁻ ξ : Ξ, (∑ p ∈ s, f p ξ) ∂ν ≤ _
  rw [lintegral_finsetSum s (fun p _ => hm p)]
  unfold ballCoverCost
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity [hy.1 p])]
  apply Finset.sum_le_sum
  intro p hp
  rw [show (∫⁻ ξ, f p ξ ∂ν) =
      ENNReal.ofReal (((γ-d p.1 p.2)^2)⁻¹) * ν
        {ξ | p ∈ randBallSelected d γ u y ord ξ} by exact lintegral_indicator_const (hs p) _,
    show ν {ξ | p ∈ randBallSelected d γ u y ord ξ} = _ from randBall_select_prob d γ u y ord hall hu p,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (((γ-d p.1 p.2)^2)⁻¹))]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (((γ-d p.1 p.2)^2)⁻¹), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (randBall_prob_le_cover_weight d γ u y p hu (hy.1 p)) (by positivity)

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_iid_one_stream_bounds {ι : Type} (P : Instance ι) (j : ι)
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

/-- The allocated cap meets the exact single-stream accuracy requirement. -/
theorem randBall_capped_tail {ι : Type} (P : Instance ι) (j : ι) (a γ u : ℝ)
    (ha : 0 ≤ a) (hgap : a < γ) (hu : 0 < u) (n : ℕ) (hn : 0 < n)
    (hp : γ ≤ P.mean j) :
    let N := ⌈32 * ((γ-a)^2)⁻¹*(u+Real.log (n:ℝ))⌉₊
    (Measure.infinitePi (fun _ : ℕ => P.law j))
      {xs | (N : ℕ∞) < oneStreamTime (γ-a) a u xs} ≤ ENNReal.ofReal (Real.exp (-u)/(n:ℝ)) := by
  intro N
  let η := γ-a
  let ε := Real.exp (-u)/(n:ℝ)
  have hη : 0 < η := sub_pos.mpr hgap
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog0 := Real.log_nonneg hn1
  have hε : 0 < ε := div_pos (Real.exp_pos _) hnR
  have hlog : Real.log (1/ε) = u + Real.log (n:ℝ) := by
    dsimp [ε]
    rw [one_div_div, Real.log_div hnR.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hN : 32 * (u+Real.log (n:ℝ)) ≤ (N:ℝ)*η^2 := by
    have H := mul_le_mul_of_nonneg_right (Nat.le_ceil (32 * (η^2)⁻¹ * (u+Real.log (n:ℝ)))) (sq_nonneg η)
    change 32 * (η^2)⁻¹ * (u+Real.log (n:ℝ)) * η^2 ≤ (N:ℝ)*η^2 at H
    calc
      32 * (u+Real.log (n:ℝ)) = 32 * (η^2)⁻¹ * (u+Real.log (n:ℝ)) * η^2 := by
        field_simp [hη.ne']
      _ ≤ (N:ℝ)*η^2 := H
  have hc : max (4*u) (32*Real.log (1/ε)) ≤ (N:ℝ)*η^2 := by
    rw [hlog]
    exact max_le (by linarith) hN
  exact (randBall_iid_one_stream_bounds P j a η u ha hη hu).2.1 (by dsimp [η]; linarith) N ε hε hc

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- At a trigger whose exact time is determined by the observed trace, the
post-trigger unread table retains its law. The trigger need not occur on every
tape; the equation is an unnormalized event factorization. -/
theorem adaptive_stopped_suffix_event_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (P : Instance ι)
    (Q : ℕ → List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hQ : ∀ n : ℕ, MeasurableSet {ω : Tape ι | Q n (T.hist ξ ω n)})
    (hG : ∀ (n : ℕ) (m : ι → ℕ), MeasurableSet {ω : Tape ι |
      consumedVector (T.hist ξ ω n) = m ∧ Q n (T.hist ξ ω n)})
    (hdisj : Pairwise (Disjoint on (fun n : ℕ => {ω : Tape ι | Q n (T.hist ξ ω n)}))) :
    let μ := streamLaw P
    μ {ω | ∃ n, Q n (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} =
      μ {ω | ∃ n, Q n (T.hist ξ ω n)} * μ E := by
  classical
  intro μ
  let G (n : ℕ) : Set (Tape ι) := {ω | Q n (T.hist ξ ω n)}
  let D (n : ℕ) : Set (Tape ι) :=
    {ω | Q n (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E}
  have hm (n : ℕ) : MeasurableSet (D n) := by
    have he : D n = ⋃ m : ι → ℕ,
        ({ω : Tape ι | consumedVector (T.hist ξ ω n) = m ∧ Q n (T.hist ξ ω n)} ∩
          afterVector m ⁻¹' E) := by
      ext ω
      constructor
      · rintro ⟨hq,he⟩
        exact Set.mem_iUnion.mpr ⟨consumedVector (T.hist ξ ω n), ⟨rfl,hq⟩,he⟩
      · intro hω
        obtain ⟨m,⟨he,hq⟩,hm⟩ := Set.mem_iUnion.mp hω
        exact ⟨hq,he.symm ▸ hm⟩
    rw [he]
    exact MeasurableSet.iUnion (fun m => (hG n m).inter (afterVector_measurable m hE))
  have hd : Pairwise (Disjoint on D) := by
    intro n k h
    exact (hdisj h).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  have heD : {ω : Tape ι | ∃ n, Q n (T.hist ξ ω n) ∧
      afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} = ⋃ n, D n := by
    ext ω
    change (∃ n, ω ∈ D n) ↔ ω ∈ ⋃ n, D n
    exact Set.mem_iUnion.symm
  have heG : {ω : Tape ι | ∃ n, Q n (T.hist ξ ω n)} = ⋃ n, G n := by
    ext ω
    change (∃ n, ω ∈ G n) ↔ ω ∈ ⋃ n, G n
    exact Set.mem_iUnion.symm
  have hf (n : ℕ) : μ (D n) = μ (G n) * μ E :=
    adaptive_suffix_event_factor T ξ P n (Q n) E hE (hG n)
  rw [heD,heG,measure_iUnion hd hm,measure_iUnion hdisj hQ]
  simp_rw [hf]
  exact ENNReal.tsum_mul_right

end MetricMinTest.Supplement
end

section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- Concatenation preserves the scheduling of a fixed test prefix, even if a
later test uses the same sampling label. Stage identity is the list position. -/
theorem seqStatus_append_stages {ι : Type} (L R : List (Test ι)) (xs : List ℝ) :
    seqStatus (L ++ R) xs =
      match seqStatus L xs with
      | .inl j => .inl j
      | .inr false => .inr false
      | .inr true => seqStatus R (xs.drop (seqConsumed L xs)) := by
  classical
  induction L generalizing xs with
  | nil => simp [seqStatus, seqConsumed]
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      simp only [List.cons_append]
      change (match firstCrossing a η β N xs with
          | some m => seqStatus (qs ++ R) (xs.drop m)
          | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) =
        match seqStatus ((j,a,η,β,N)::qs) xs with
        | .inl i => .inl i | .inr false => .inr false | .inr true =>
          seqStatus R (xs.drop (seqConsumed ((j,a,η,β,N)::qs) xs))
      rw [hf]
      have hseq : seqStatus ((j,a,η,β,N)::qs) xs =
          (if N ≤ xs.length then Sum.inr false else Sum.inl j) := by
        change (match firstCrossing a η β N xs with
            | some m => seqStatus qs (xs.drop m)
            | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = _
        rw [hf]
      rw [hseq]
      by_cases hN : N ≤ xs.length <;> simp [hf,hN]
    | some m =>
      rw [List.cons_append, seqStatus_cons_crossing j a η β N _ xs m hf,
        seqStatus_cons_crossing j a η β N _ xs m hf, ih]
      simp only [seqConsumed,hf,List.drop_drop,Nat.add_comm]

/-- Extending an observation list cannot remove or change a crossing already seen. -/
theorem firstCrossing_stable_of_take (a η β : ℝ) (N : ℕ) (xs : List ℝ) (k m : ℕ)
    (h : firstCrossing a η β N (xs.take k) = some m) :
    firstCrossing a η β N xs = some m := by
  cases h' : firstCrossing a η β N xs with
  | none =>
    rw [firstCrossing_none_take a η β N xs k h'] at h
    cases h
  | some n =>
    rw [firstCrossing_take a η β N xs n k h'] at h
    split at h
    · exact congrArg some (Option.some.inj h)
    · cases h

/-- Once a prefix of tests accepts, its exact consumption and outcome are fixed
by the observations already read. -/
theorem seqSuccess_stable_of_take {ι : Type} (L : List (Test ι)) (xs : List ℝ)
    (k : ℕ) (h : seqStatus L (xs.take k) = Sum.inr true) :
    seqStatus L xs = Sum.inr true ∧ seqConsumed L xs = seqConsumed L (xs.take k) := by
  classical
  induction L generalizing xs k with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N (xs.take k) with
    | none =>
      change (match firstCrossing a η β N (xs.take k) with
        | some m => seqStatus qs ((xs.take k).drop m)
        | none => if N ≤ (xs.take k).length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      rw [hf] at h
      change (if N ≤ (xs.take k).length then Sum.inr false else Sum.inl j) = Sum.inr true at h
      by_cases hN : N ≤ (xs.take k).length
      · rw [if_pos hN] at h; cases h
      · rw [if_neg hN] at h; cases h
    | some m =>
      have hlong := firstCrossing_stable_of_take a η β N xs k m hf
      rw [seqStatus_cons_crossing j a η β N _ _ m hf,List.drop_take] at h
      have hh := ih (xs.drop m) (k-m) h
      refine ⟨?_,?_⟩
      · rw [seqStatus_cons_crossing j a η β N _ xs m hlong]
        exact hh.1
      · simp only [seqConsumed,hlong,hf,List.drop_take,hh.2]

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_accept_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : ι × ι → Bool) (h : List (ι × ℝ)) :
    (randBall d γ u y ord).accept ξ h =
    if randBallSelected d γ u y ord ξ = [] then false else
    (seqStatus (randBallTests d γ u y ord ξ) (h.map Prod.snd)).elim (fun _ => false) id := by
  classical
  rfl

theorem randBall_hasBorelTrace {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) :
    (randBall d γ u y ord).HasBorelTrace := by
  classical
  intro Ω _ ξ ω hmξ hmω slots
  let S := (ι × ι) → Bool
  let seed : Ω → S := ξ
  have hm : Measurable seed := hmξ
  let obs (p : Ω) := (slottedTrace (ω p) slots).map Prod.snd
  have hstatus (k : S) (v : ι ⊕ Bool) : MeasurableSet {p : Ω |
      seqStatus (randBallTests d γ u y ord k) (obs p) = v} :=
    seqStatus_fibre_measurable _ obs slots.length (fun p => by simp [obs,slottedTrace_length])
      (by simpa [obs] using slottedTrace_obs_measurable ω hmω slots 0) v
  have hseed (k : S) : MeasurableSet {p : Ω | seed p = k} := hm (measurableSet_singleton k)
  constructor
  · intro q
    change MeasurableSet {p : Ω | (randBall d γ u y ord).next (seed p) (slottedTrace (ω p) slots) = q}
    apply fibre_measurable_bind seed (fun k p => (randBall d γ u y ord).next k (slottedTrace (ω p) slots))
      hseed
    intro k v
    simp only [randBall_next_exact d γ u y ord k]
    by_cases h : randBallSelected d γ u y ord k = []
    · simp [h]
    · simp only [h, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim some (fun _ => none)) (hstatus k) v
  · change MeasurableSet {p : Ω | (randBall d γ u y ord).accept (seed p) (slottedTrace (ω p) slots) = true}
    apply fibre_measurable_bind seed (fun k p => (randBall d γ u y ord).accept k (slottedTrace (ω p) slots))
      hseed
    intro k v
    simp only [randBall_accept_exact d γ u y ord k]
    by_cases h : randBallSelected d γ u y ord k = []
    · simp [h]
    · simp only [h, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim (fun _ => false) id) (hstatus k) v

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- At stage k, the observable prefix first completes the preceding stages.
The preceding stages are listed explicitly, not identified by their arm labels. -/
def prefixFirstSuccess {ι : Type} (L : List (Test ι)) (n : ℕ) (h : List (ι × ℝ)) : Prop :=
  h.length = n ∧ seqStatus L (h.map Prod.snd) = Sum.inr true ∧
  ∀ k < n, seqStatus L ((h.take k).map Prod.snd) ≠ Sum.inr true

theorem prefixFirstSuccess_disjoint {ι : Type} [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (L : List (Test ι)) :
    Pairwise (Disjoint on (fun n : ℕ => {ω : Tape ι | prefixFirstSuccess L n (T.hist ξ ω n)})) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro ω hn hm
  rcases Nat.lt_or_gt_of_ne hnm with h | h
  · have he := hist_take_eq_hist T ξ ω m n (by rw [hm.1]; exact h.le)
    exact hm.2.2 n h (by rw [he]; exact hn.2.1)
  · have he := hist_take_eq_hist T ξ ω n m (by rw [hn.1]; exact h.le)
    exact hn.2.2 m h (by rw [he]; exact hm.2.1)

theorem prefixFirstSuccess_slotted_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (L : List (Test ι)) (n : ℕ) (ω : Ω → Tape ι) (hm : Measurable ω)
    (slots : List (ι × ℕ)) :
    MeasurableSet {p | prefixFirstSuccess L n (slottedTrace (ω p) slots)} := by
  have H (s : List (ι × ℕ)) : MeasurableSet {p |
      seqStatus L ((slottedTrace (ω p) s).map Prod.snd) = Sum.inr true} :=
    seqStatus_fibre_measurable L _ s.length (fun p => by simp [slottedTrace_length])
      (by simpa using slottedTrace_obs_measurable ω hm s 0) _
  change MeasurableSet ({p | (slottedTrace (ω p) slots).length = n} ∩
    ({p | seqStatus L ((slottedTrace (ω p) slots).map Prod.snd) = Sum.inr true} ∩
      {p | ∀ k < n, seqStatus L (((slottedTrace (ω p) slots).take k).map Prod.snd) ≠ Sum.inr true}))
  have he : {p | ∀ k < n, seqStatus L (((slottedTrace (ω p) slots).take k).map Prod.snd) ≠ Sum.inr true} =
      ⋂ k : ℕ, {p | k < n → seqStatus L ((slottedTrace (ω p) (slots.take k)).map Prod.snd) ≠ Sum.inr true} := by
    ext p
    simp [slottedTrace_take]
  rw [he]
  have hl : MeasurableSet {p : Ω | (slottedTrace (ω p) slots).length = n} := by
    simp only [slottedTrace_length]
    exact MeasurableSet.const _
  refine hl.inter ((H slots).inter (MeasurableSet.iInter fun k => ?_))
  by_cases hk : k < n
  · simp only [hk, true_implies]
    exact (H (slots.take k)).compl
  · simp [hk]

theorem randBall_fixed_stage_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (L : List (Test ι)) (n : ℕ) :
    MeasurableSet {ω : Tape ι | prefixFirstSuccess L n ((randBall d γ u y ord).hist ξ ω n)} ∧
    ∀ m : ι → ℕ, MeasurableSet {ω : Tape ι |
      consumedVector ((randBall d γ u y ord).hist ξ ω n) = m ∧
      prefixFirstSuccess L n ((randBall d γ u y ord).hist ξ ω n)} := by
  classical
  let T := randBall d γ u y ord
  have hB := randBall_hasBorelTrace d γ u y ord
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa [fixedHistory_slots, slottedTrace] using
      (hB (T.Ξ × Tape ι) Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)).1 q
  have hpre (qs : List (Option ι)) :
      MeasurableSet {p : T.Ξ × Tape ι | prefixFirstSuccess L n (fixedHistory p.2 qs)} := by
    simpa [fixedHistory_slots, slottedTrace] using
      prefixFirstSuccess_slotted_measurable L n (Prod.snd : T.Ξ × Tape ι → Tape ι)
        measurable_snd (fixedSlots qs)
  let pair : Tape ι → T.Ξ × Tape ι := fun w => (ξ,w)
  have hpair : Measurable pair := measurable_const.prodMk measurable_id
  constructor
  · exact hpair (hist_event_measurable_of_fixed_paths T hn (fun _ _ h => prefixFirstSuccess L n h) hpre n)
  · intro m
    have H := hist_event_measurable_of_fixed_paths T hn
      (fun _ _ h => consumedVector h = m ∧ prefixFirstSuccess L n h) ?_ n
    · exact hpair H
    · intro qs
      have hc (p : T.Ξ × Tape ι) :
          consumedVector (fixedHistory p.2 qs) = consumedVector (fixedHistory (fun _ _ => 0) qs) := by
        funext i
        exact fixedHistory_count_const i p.2 _ qs
      simp_rw [hc]
      exact (MeasurableSet.const _).inter (hpre qs)

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem seqStatus_success_split {ι : Type} (L R : List (Test ι)) (xs : List ℝ)
    (h : seqStatus (L ++ R) xs = Sum.inr true) :
    seqStatus L xs = Sum.inr true ∧ seqStatus R (xs.drop (seqConsumed L xs)) = Sum.inr true := by
  rw [seqStatus_append_stages] at h
  cases hL : seqStatus L xs with
  | inl j => rw [hL] at h; cases h
  | inr b =>
    cases b
    · rw [hL] at h; cases h
    · exact ⟨rfl, by simpa only [hL] using h⟩

theorem seqSuccess_first_at_consumed {ι : Type} (L : List (Test ι)) (h : List (ι × ℝ))
    (hs : seqStatus L (h.map Prod.snd) = Sum.inr true) :
    prefixFirstSuccess L (seqConsumed L (h.map Prod.snd))
      (h.take (seqConsumed L (h.map Prod.snd))) := by
  let k := seqConsumed L (h.map Prod.snd)
  have hk : k ≤ h.length := by simpa [k] using seqConsumed_le_length L (h.map Prod.snd)
  refine ⟨?_,?_,?_⟩
  · change (h.take k).length = k
    rw [List.length_take,min_eq_left hk]
  · rw [List.map_take]
    exact seqStatus_terminal_at_consumed L (h.map Prod.snd) true hs
  · intro j hj hj'
    rw [List.take_take,min_eq_left hj.le,List.map_take] at hj'
    have hc := (seqSuccess_stable_of_take L (h.map Prod.snd) j hj').2
    have hh := seqConsumed_le_length L ((h.map Prod.snd).take j)
    simp only [List.length_take] at hh
    change j < k at hj
    change k = _ at hc
    omega

/-- An accepting complete run implies that each specified test actually ran
and crossed on its own newly consumed original tape. The prefix L distinguishes
the stage even when multiple balls have the same center. -/
theorem randBall_accept_stage_crossing {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι)
    (L R : List (Test ι)) (q : Test ι)
    (hL : randBallTests d γ u y ord ξ = L ++ q :: R)
    (hacc : (randBall d γ u y ord).Accepts ξ ω) :
    ∃ k, prefixFirstSuccess L k ((randBall d γ u y ord).hist ξ ω k) ∧
      oneStreamTime q.2.2.1 q.2.1 q.2.2.2.1
        (afterVector (consumedVector ((randBall d γ u y ord).hist ξ ω k)) ω q.1)
          ≤ (q.2.2.2.2 : ℕ∞) := by
  classical
  rcases q with ⟨j,a,η,β,N⟩
  let T := randBall d γ u y ord
  rcases hacc with ⟨t,_,hacc⟩
  change T.accept ξ (T.hist ξ ω t) = true at hacc
  let h := T.hist ξ ω t
  change (randBall d γ u y ord).accept ξ h = true at hacc
  rw [randBall_accept_exact d γ u y ord ξ h] at hacc
  have hn : randBallSelected d γ u y ord ξ ≠ [] := by
    intro he
    rw [if_pos he] at hacc
    cases hacc
  rw [if_neg hn, hL] at hacc
  have hfull : seqStatus (L ++ (j,a,η,β,N)::R) (h.map Prod.snd) = Sum.inr true := by
    cases he : seqStatus (L ++ (j,a,η,β,N)::R) (h.map Prod.snd) with
    | inl x => rw [he] at hacc; cases hacc
    | inr b => rw [he] at hacc; exact congrArg Sum.inr hacc
  obtain ⟨hs,hrest⟩ := seqStatus_success_split L ((j,a,η,β,N)::R) _ hfull
  let k := seqConsumed L (h.map Prod.snd)
  let xs := (h.map Prod.snd).drop k
  have hk : k ≤ h.length := by simpa [k] using seqConsumed_le_length L (h.map Prod.snd)
  have hbegin := seqSuccess_first_at_consumed L h hs
  have he := hist_take_eq_hist T ξ ω t k hk
  change prefixFirstSuccess L k (h.take k) at hbegin
  rw [he] at hbegin
  refine ⟨k,hbegin,?_⟩
  change seqStatus ((j,a,η,β,N)::R) xs = Sum.inr true at hrest
  have hhit : ∃ m, firstCrossing a η β N xs = some m := by
    cases hc : firstCrossing a η β N xs with
    | some m => exact ⟨m,rfl⟩
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus R (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at hrest
      rw [hc] at hrest
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr true at hrest
      by_cases hw : N ≤ xs.length
      · rw [if_pos hw] at hrest; cases hrest
      · rw [if_neg hw] at hrest; cases hrest
  obtain ⟨m,hm⟩ := hhit
  obtain ⟨hmN,hml,_,hmpos,hcross⟩ := firstCrossing_some_certificate a η β N m xs hm
  have hkm : k+m ≤ h.length := by
    simp only [xs,List.length_drop,List.length_map] at hml
    omega
  have hlabels (s : ℕ) (hsm : s < m) (hv : k+s < h.length) : h[k+s].1 = j := by
    have hr := hist_replay_label T ξ ω t (k+s) hv
    change (randBall d γ u y ord).next ξ (h.take (k+s)) = some h[k+s].1 at hr
    rw [randBall_next_exact d γ u y ord ξ (h.take (k+s)),if_neg hn,hL] at hr
    let obs := h.map Prod.snd
    have hprefix : seqStatus L (obs.take k) = Sum.inr true :=
      seqStatus_terminal_at_consumed L obs true hs
    have hpre' : seqStatus L ((obs.take (k+s)).take k) = Sum.inr true := by
      rwa [List.take_take, min_eq_left (Nat.le_add_right _ _)]
    obtain ⟨hs',hc'⟩ := seqSuccess_stable_of_take L (obs.take (k+s)) k hpre'
    have htake : seqConsumed L (obs.take k) = k :=
      (seqSuccess_stable_of_take L obs k hprefix).2.symm
    rw [List.take_take, min_eq_left (Nat.le_add_right _ _), htake] at hc'
    rw [List.map_take,seqStatus_append_stages,hs'] at hr
    change (seqStatus ((j,a,η,β,N)::R) ((obs.take (k+s)).drop (seqConsumed L (obs.take (k+s))))).elim
      some (fun _ => none) = some h[k+s].1 at hr
    rw [hc',List.drop_take,Nat.add_sub_cancel_left] at hr
    change (seqStatus ((j,a,η,β,N)::R) (xs.take s)).elim some (fun _ => none) = _ at hr
    have hc := firstCrossing_take a η β N xs m s hm
    rw [if_neg (Nat.not_le.mpr hsm)] at hc
    have hpend := seqStatus_cons_pending j a η β N R _ hc (by simp; omega)
    rw [hpend] at hr
    exact (Option.some.inj hr).symm
  have hs' := oneStreamStat_hist_tail T ξ ω t j k m η a hkm hlabels
  rw [List.map_drop] at hs'
  change oneStreamStat η a (fun s => xs.getD s 0) m =
    oneStreamStat η a (fun s => ω j (streamCount j (h.take k)+s)) m at hs'
  rw [he] at hs'
  have hc : β ≤ oneStreamStat η a (afterVector (consumedVector (T.hist ξ ω k)) ω j) m := by
    change β ≤ oneStreamStat η a (fun s => ω j (streamCount j (T.hist ξ ω k)+s)) m
    rw [← hs']
    exact hcross
  change oneStreamTime η a β (afterVector (consumedVector (T.hist ξ ω k)) ω j) ≤ (N : ℕ∞)
  unfold oneStreamTime
  exact iInf_le_of_le m (iInf_le_of_le ⟨hmpos,hc⟩ (by exact_mod_cast hmN))

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_accepts_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) :
    MeasurableSet {p : (randBall d γ u y ord).Ξ × Tape ι |
      (randBall d γ u y ord).Accepts p.1 p.2} := by
  let T := randBall d γ u y ord
  have hB := randBall_hasBorelTrace d γ u y ord
  have H (qs : List (Option ι)) :=
    hB (T.Ξ × Tape ι) Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa [fixedHistory_slots, slottedTrace] using (H qs).1 q
  have hp (qs : List (Option ι)) : MeasurableSet {p : T.Ξ × Tape ι |
      T.next p.1 (fixedHistory p.2 qs) = none ∧ T.accept p.1 (fixedHistory p.2 qs) = true} := by
    refine (hn qs none).inter ?_
    change MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true}
    simp only [fixedHistory_slots]
    exact (H qs).2
  have hs (n : ℕ) := hist_event_measurable_of_fixed_paths T hn
    (fun ξ _ h => T.next ξ h = none ∧ T.accept ξ h = true) hp n
  change MeasurableSet {p : T.Ξ × Tape ι | T.Accepts p.1 p.2}
  have he : {p : T.Ξ × Tape ι | T.Accepts p.1 p.2} =
      ⋃ n : ℕ, {p : T.Ξ × Tape ι |
        T.next p.1 (T.hist p.1 p.2 n) = none ∧ T.accept p.1 (T.hist p.1 p.2 n) = true} := by
    ext p
    simp [Tester.Accepts]
  rw [he]
  exact MeasurableSet.iUnion hs

theorem randBall_private_probability {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) (hu : 0 ≤ u) :
    IsProbabilityMeasure (randBall d γ u y ord).μξ := by
  let μ : (ι × ι) → Measure Bool := fun p => randBallBitLaw (randBallProb d γ u y p)
  letI (p : ι × ι) : IsProbabilityMeasure (μ p) :=
    randBallBitLaw_probability (randBall_prob_mem_unit d γ u y p hu)
  change IsProbabilityMeasure (Measure.pi μ)
  infer_instance

/-- Acceptance at a fixed seed is bounded by the null crossing probability of
any selected ball covering a violating arm. Repeated centers are allowed. -/
theorem randBall_fixed_seed_null {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u : ℝ) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hu : 0 < u) (ξ : (randBall d γ u y ord).Ξ)
    (P : Instance ι) (hP : InClass d P) (i : ι) (hi : P.mean i < 0)
    (p : ι × ι) (hp : p ∈ randBallSelected d γ u y ord ξ)
    (hcover : d i p.1 ≤ d p.1 p.2) :
    (streamLaw P) {ω | (randBall d γ u y ord).Accepts ξ ω} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  classical
  have hπ : 0 < randBallProb d γ u y p := by
    unfold randBallSelected at hp
    exact (of_decide_eq_true (List.mem_filter.mp hp).2).2
  have hrad : d p.1 p.2 < γ := by
    unfold randBallProb at hπ
    split at hπ
    · rename_i h; exact h.1
    · linarith
  have ha : 0 ≤ d p.1 p.2 := by
    have H := hd.2.2 p.1 p.2 p.1
    rw [hd.1 p.1, ← hd.2.1 p.1 p.2] at H
    linarith
  have hμ : P.mean p.1 ≤ d p.1 p.2 := by
    have H := (le_abs_self (P.mean p.1 - P.mean i)).trans (hP p.1 i)
    rw [hd.2.1 p.1 i] at H
    linarith
  let T := randBall d γ u y ord
  let a := d p.1 p.2
  let η := γ-a
  let N := ⌈32*(η^2)⁻¹*(u+Real.log ((randBallSelected d γ u y ord ξ).length:ℝ))⌉₊
  let q : Test ι := (p.1,a,η,u,N)
  have hq : q ∈ randBallTests d γ u y ord ξ := List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨L,R,hLR⟩ := List.append_of_mem hq
  let Q (n : ℕ) := prefixFirstSuccess L n
  let E : Set (Tape ι) := {ω | oneStreamTime η a u (ω p.1) ≤ (N:ℕ∞)}
  have hmE : MeasurableSet E := by
    have hm : Measurable (fun ω : Tape ι => ω p.1) := measurable_pi_apply p.1
    have H := (oneStreamTime_measurable η a u).comp hm
    refine (measurableSet_le H (measurable_const (a:=((N : ℕ∞) : ℝ≥0∞)))).congr ?_
    ext ω
    exact ENat.toENNReal_strictMono.le_iff_le
  have hfact := adaptive_stopped_suffix_event_factor T ξ P Q E hmE
    (fun n => (randBall_fixed_stage_measurable d γ u y ord ξ L n).1)
    (fun n => (randBall_fixed_stage_measurable d γ u y ord ξ L n).2)
    (prefixFirstSuccess_disjoint T ξ L)
  dsimp only at hfact
  have hprob : (streamLaw P) E ≤ ENNReal.ofReal (Real.exp (-u)) := by
    let A : Set (ℕ → ℝ) := {xs | oneStreamTime η a u xs ≤ (N : ℕ∞)}
    have hmA : MeasurableSet A := by
      refine (measurableSet_le (oneStreamTime_measurable η a u)
        (measurable_const (a:=((N : ℕ∞) : ℝ≥0∞)))).congr ?_
      ext xs
      exact ENat.toENNReal_strictMono.le_iff_le
    change (streamLaw P) ((fun ω : Tape ι => ω p.1) ⁻¹' A) ≤ _
    rw [← Measure.map_apply (measurable_pi_apply p.1) hmA]
    unfold streamLaw
    rw [Measure.infinitePi_map_eval]
    exact (randBall_iid_one_stream_bounds P p.1 a η u ha (sub_pos.mpr hrad) hu).1 hμ N
  refine (measure_mono (t := {ω | ∃ n, Q n (T.hist ξ ω n) ∧
    afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E}) ?_).trans ?_
  · intro ω h
    exact randBall_accept_stage_crossing d γ u y ord ξ ω L R q hLR h
  · rw [hfact]
    calc
      _ ≤ (streamLaw P) Set.univ * (streamLaw P) E := by gcongr; exact Set.subset_univ _
      _ ≤ ENNReal.ofReal (Real.exp (-u)) := by simpa using hprob

/-- Exact first error guarantee in Theorem D.2. -/
theorem randBall_false_acceptance {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u : ℝ) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hall : ∀ p, p ∈ ord) (hy : IsBallCover d γ y) (hu : 0 < u)
    (P : Instance ι) (hP : InClass d P) (hviol : IsViolating P) :
    ((randBall d γ u y ord).μξ.prod (streamLaw P))
      {p | (randBall d γ u y ord).Accepts p.1 p.2} ≤ ENNReal.ofReal (2*Real.exp (-u)) := by
  classical
  obtain ⟨i,hi⟩ := hviol
  let T := randBall d γ u y ord
  letI : IsProbabilityMeasure T.μξ := randBall_private_probability d γ u y ord hu.le
  let S := (ι × ι) → Bool
  let bad : Set S := {ξ | ∀ p ∈ randBallSelected d γ u y ord ξ, ¬ (d i p.1 ≤ d p.1 p.2)}
  have hm : MeasurableSet bad := Set.to_countable bad |>.measurableSet
  let E : Set (S × Tape ι) := {p | T.Accepts p.1 p.2}
  let e := ENNReal.ofReal (Real.exp (-u))
  have hg (s : S) (hs : s ∉ bad) : (streamLaw P) ((fun o : Tape ι => (s,o)) ⁻¹' E) ≤ e := by
    change ¬ (∀ p ∈ randBallSelected d γ u y ord s, ¬ (d i p.1 ≤ d p.1 p.2)) at hs
    push_neg at hs
    obtain ⟨p,hp,hcover⟩ := hs
    exact randBall_fixed_seed_null d hd γ u y ord hu s P hP i hi p hp hcover
  have h := finiteSeed_error_split T.μξ (streamLaw P) bad hm E
    (randBall_accepts_measurable d γ u y ord) e e
    (randBall_no_cover_has_small_mass d γ u y ord hall hy hu i) hg
  have he : e+e = ENNReal.ofReal (2*Real.exp (-u)) := by
    dsimp [e]
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]
  exact h.trans_eq he

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem seqStatus_reject_at_stage {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (h : seqStatus tests xs = Sum.inr false) :
    ∃ (L R : List (Test ι)) (q : Test ι), tests = L ++ q :: R ∧
      seqStatus L xs = Sum.inr true ∧
      let k := seqConsumed L xs
      k+q.2.2.2.2 ≤ xs.length ∧
      firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (xs.drop k) = none := by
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
      have hN : N ≤ xs.length := by
        by_contra ht
        rw [if_neg ht] at h
        cases h
      exact ⟨[],qs,(j,a,η,β,N),rfl,rfl,by simpa [seqConsumed] using hN,by simpa [seqConsumed] using hf⟩
    | some m =>
      rw [seqStatus_cons_crossing j a η β N _ _ m hf] at h
      obtain ⟨L,R,q,hq,hL,hcap,hfail⟩ := ih (xs.drop m) h
      refine ⟨(j,a,η,β,N)::L,R,q,by simp only [List.cons_append,hq],?_,?_,?_⟩
      · rwa [seqStatus_cons_crossing j a η β N _ _ m hf]
      · simp only [seqConsumed,hf,List.length_drop] at hcap ⊢
        have hpre := (firstCrossing_some_certificate a η β N m xs hf).2.1
        omega
      · simp only [seqConsumed,hf]
        simpa [List.drop_drop,Nat.add_comm] using hfail

theorem randBall_not_accept_stage_failure {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι)
    (hn : randBallSelected d γ u y ord ξ ≠ [])
    (hnacc : ¬ (randBall d γ u y ord).Accepts ξ ω) :
    ∃ (L R : List (Test ι)) (q : Test ι), randBallTests d γ u y ord ξ = L ++ q :: R ∧
      ∃ k, prefixFirstSuccess L k ((randBall d γ u y ord).hist ξ ω k) ∧
      (q.2.2.2.2 : ℕ∞) < oneStreamTime q.2.2.1 q.2.1 q.2.2.2.1
        (afterVector (consumedVector ((randBall d γ u y ord).hist ξ ω k)) ω q.1) := by
  classical
  let T := randBall d γ u y ord
  have hnstop : ∃ t, T.next ξ (T.hist ξ ω t) = none := by
    by_contra hc
    apply randBall_stops_every_input d γ u y ord ξ ω
    have H (t : ℕ) : ¬ T.next ξ (T.hist ξ ω t) = none := fun h => hc ⟨t,h⟩
    change T.stopTime ξ ω = ⊤
    simp [Tester.stopTime,H]
  obtain ⟨t,ht⟩ := hnstop
  let h := T.hist ξ ω t
  have hf : T.accept ξ h = false := by
    cases hq : T.accept ξ h
    · rfl
    · exact (hnacc ⟨t,ht,hq⟩).elim
  change (randBall d γ u y ord).accept ξ h = false at hf
  change (randBall d γ u y ord).next ξ h = none at ht
  rw [randBall_accept_exact d γ u y ord ξ h,if_neg hn] at hf
  rw [randBall_next_exact d γ u y ord ξ h,if_neg hn] at ht
  have hfull : seqStatus (randBallTests d γ u y ord ξ) (h.map Prod.snd) = Sum.inr false := by
    cases hq : seqStatus (randBallTests d γ u y ord ξ) (h.map Prod.snd) with
    | inl j => rw [hq] at ht; cases ht
    | inr b => rw [hq] at hf; exact congrArg Sum.inr hf
  obtain ⟨L,R,q,hL,hs,hcap,hfail⟩ := seqStatus_reject_at_stage _ _ hfull
  rcases q with ⟨j,a,η,β,N⟩
  let k := seqConsumed L (h.map Prod.snd)
  let xs := (h.map Prod.snd).drop k
  change k+N ≤ (h.map Prod.snd).length at hcap
  simp only [List.length_map] at hcap
  change firstCrossing a η β N xs = none at hfail
  have hk : k ≤ h.length := by omega
  have hbegin := seqSuccess_first_at_consumed L h hs
  have he := hist_take_eq_hist T ξ ω t k hk
  change prefixFirstSuccess L k (h.take k) at hbegin
  rw [he] at hbegin
  refine ⟨L,R,(j,a,η,β,N),hL,k,hbegin,?_⟩
  have hlabels (s : ℕ) (hsN : s < N) (hv : k+s < h.length) : h[k+s].1 = j := by
    have hr := hist_replay_label T ξ ω t (k+s) hv
    change (randBall d γ u y ord).next ξ (h.take (k+s)) = some h[k+s].1 at hr
    rw [randBall_next_exact d γ u y ord ξ (h.take (k+s)),if_neg hn,hL] at hr
    let obs := h.map Prod.snd
    have hprefix : seqStatus L (obs.take k) = Sum.inr true :=
      seqStatus_terminal_at_consumed L obs true hs
    have hpre' : seqStatus L ((obs.take (k+s)).take k) = Sum.inr true := by
      rwa [List.take_take,min_eq_left (Nat.le_add_right _ _)]
    obtain ⟨hs',hc'⟩ := seqSuccess_stable_of_take L (obs.take (k+s)) k hpre'
    have htake : seqConsumed L (obs.take k) = k :=
      (seqSuccess_stable_of_take L obs k hprefix).2.symm
    rw [List.take_take,min_eq_left (Nat.le_add_right _ _),htake] at hc'
    rw [List.map_take,seqStatus_append_stages,hs'] at hr
    change (seqStatus ((j,a,η,β,N)::R) ((obs.take (k+s)).drop (seqConsumed L (obs.take (k+s))))).elim
      some (fun _ => none) = some h[k+s].1 at hr
    rw [hc',List.drop_take,Nat.add_sub_cancel_left] at hr
    change (seqStatus ((j,a,η,β,N)::R) (xs.take s)).elim some (fun _ => none) = _ at hr
    have hc := firstCrossing_none_take a η β N xs s hfail
    have hp := seqStatus_cons_pending j a η β N R _ hc (by simp; omega)
    rw [hp] at hr
    exact (Option.some.inj hr).symm
  have hfail' (m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
      oneStreamStat η a (afterVector (consumedVector (T.hist ξ ω k)) ω j) m < β := by
    have hs' := oneStreamStat_hist_tail T ξ ω t j k m η a (by change k+m ≤ h.length; omega)
      (fun s hs hv => hlabels s (hs.trans_le hmN) hv)
    rw [List.map_drop] at hs'
    change oneStreamStat η a (fun s => xs.getD s 0) m =
      oneStreamStat η a (fun s => ω j (streamCount j (h.take k)+s)) m at hs'
    rw [he] at hs'
    change oneStreamStat η a (fun s => ω j (streamCount j (T.hist ξ ω k)+s)) m < β
    rw [← hs']
    exact firstCrossing_none_certificate a η β N xs (by
      simp only [xs,List.length_drop,List.length_map]; omega) hfail m hm hmN
  change (N : ℕ∞) < oneStreamTime η a β (afterVector (consumedVector (T.hist ξ ω k)) ω j)
  refine (show (N : ℕ∞) < ((N+1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self N).trans_le ?_
  unfold oneStreamTime
  refine le_iInf fun m => le_iInf fun hm => ?_
  have hNm : N < m := lt_of_not_ge (fun hh => (not_le_of_gt (hfail' m hm.1 hh)) hm.2)
  exact_mod_cast hNm

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_stage_fail_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u : ℝ) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hu : 0 < u) (ξ : (randBall d γ u y ord).Ξ)
    (P : Instance ι) (hP : IsPositive d γ P) (L : List (Test ι)) (q : Test ι)
    (hq : q ∈ randBallTests d γ u y ord ξ) :
    let T := randBall d γ u y ord
    (streamLaw P) {ω | ∃ n, prefixFirstSuccess L n (T.hist ξ ω n) ∧
      (q.2.2.2.2 : ℕ∞) < oneStreamTime q.2.2.1 q.2.1 q.2.2.2.1
        (afterVector (consumedVector (T.hist ξ ω n)) ω q.1)} ≤
      ENNReal.ofReal (Real.exp (-u) / ((randBallSelected d γ u y ord ξ).length : ℝ)) := by
  classical
  intro T
  let Z := randBallSelected d γ u y ord ξ
  change q ∈ Z.map _ at hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have hn : 0 < Z.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hp)
  have hπ : 0 < randBallProb d γ u y p := by
    change p ∈ randBallSelected d γ u y ord ξ at hp
    unfold randBallSelected at hp
    exact (of_decide_eq_true (List.mem_filter.mp hp).2).2
  have hrad : d p.1 p.2 < γ := by
    unfold randBallProb at hπ
    split at hπ
    · rename_i h; exact h.1
    · linarith
  have ha : 0 ≤ d p.1 p.2 := by
    have H := hd.2.2 p.1 p.2 p.1
    rw [hd.1 p.1, ← hd.2.1 p.1 p.2] at H
    linarith
  let a := d p.1 p.2
  let η := γ-a
  let N := ⌈32*(η^2)⁻¹*(u+Real.log (Z.length:ℝ))⌉₊
  let Q (n : ℕ) := prefixFirstSuccess L n
  let A : Set (ℕ → ℝ) := {xs | (N : ℕ∞) < oneStreamTime η a u xs}
  have hmA : MeasurableSet A := by
    refine (measurableSet_lt (measurable_const (a:=((N : ℕ∞) : ℝ≥0∞)))
      (oneStreamTime_measurable η a u)).congr ?_
    ext xs
    exact ENat.toENNReal_strictMono.lt_iff_lt
  let f (ω : Tape ι) := ω p.1
  let E := f ⁻¹' A
  have hm : Measurable f := measurable_pi_apply p.1
  have hmE : MeasurableSet E := hm hmA
  have hfact := adaptive_stopped_suffix_event_factor T ξ P Q E hmE
    (fun n => (randBall_fixed_stage_measurable d γ u y ord ξ L n).1)
    (fun n => (randBall_fixed_stage_measurable d γ u y ord ξ L n).2)
    (prefixFirstSuccess_disjoint T ξ L)
  dsimp only at hfact
  have hprob : (streamLaw P) E ≤ ENNReal.ofReal (Real.exp (-u)/(Z.length:ℝ)) := by
    change (streamLaw P) (f ⁻¹' A) ≤ _
    rw [← Measure.map_apply hm hmA]
    unfold streamLaw
    rw [show f = Function.eval p.1 by rfl, Measure.infinitePi_map_eval]
    exact randBall_capped_tail P p.1 a γ u ha hrad hu Z.length hn (hP.2 _)
  change (streamLaw P) {ω | ∃ n, Q n (T.hist ξ ω n) ∧
    afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} ≤
      ENNReal.ofReal (Real.exp (-u)/(Z.length:ℝ))
  rw [hfact]
  calc
    _ ≤ (streamLaw P) Set.univ * (streamLaw P) E := by gcongr; exact Set.subset_univ _
    _ ≤ _ := by simpa using hprob

theorem randBall_fixed_seed_positive {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u : ℝ) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hu : 0 < u) (ξ : (randBall d γ u y ord).Ξ)
    (P : Instance ι) (hP : IsPositive d γ P)
    (hn : randBallSelected d γ u y ord ξ ≠ []) :
    (streamLaw P) {ω | ¬ (randBall d γ u y ord).Accepts ξ ω} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  classical
  let T := randBall d γ u y ord
  let tests := randBallTests d γ u y ord ξ
  let Z := randBallSelected d γ u y ord ξ
  have hnZ : 0 < Z.length := List.length_pos_iff.mpr hn
  have hl : tests.length = Z.length := List.length_map _
  let Q (j : Fin tests.length) : Test ι := tests[j]
  let D (j : Fin tests.length) : Set (Tape ι) := {ω | ∃ n,
    prefixFirstSuccess (tests.take j) n (T.hist ξ ω n) ∧
    ((Q j).2.2.2.2 : ℕ∞) < oneStreamTime (Q j).2.2.1 (Q j).2.1 (Q j).2.2.2.1
      (afterVector (consumedVector (T.hist ξ ω n)) ω (Q j).1)}
  have hsub : {ω | ¬ T.Accepts ξ ω} ⊆ ⋃ j, D j := by
    intro ω hω
    obtain ⟨L,R,q,hLR,n,hpre,hfail⟩ := randBall_not_accept_stage_failure d γ u y ord ξ ω hn hω
    change tests = L ++ q :: R at hLR
    have hj : L.length < tests.length := by simp [hLR]
    let j : Fin tests.length := ⟨L.length,hj⟩
    have htake : tests.take j = L := by
      change tests.take L.length = L
      simp [hLR]
    have hget : Q j = q := by
      change tests[L.length] = q
      have hh := List.getElem_append_right (as:=L) (bs:=q::R) (i:=L.length) le_rfl
        (h₂ := by simpa [hLR] using hj)
      simp only [Nat.sub_self,List.getElem_cons_zero] at hh
      have ho : tests[L.length]? = some q := by
        rw [hLR, List.getElem?_eq_getElem (by simpa [hLR] using hj), hh]
      rw [List.getElem?_eq_getElem hj] at ho
      exact Option.some.inj ho
    refine mem_iUnion.mpr ⟨j,n,?_⟩
    change prefixFirstSuccess (tests.take j) n (T.hist ξ ω n) ∧
      ((Q j).2.2.2.2 : ℕ∞) < oneStreamTime (Q j).2.2.1 (Q j).2.1 (Q j).2.2.2.1
        (afterVector (consumedVector (T.hist ξ ω n)) ω (Q j).1)
    rw [htake,hget]
    exact ⟨hpre,hfail⟩
  have hb (j : Fin tests.length) :
      (streamLaw P) (D j) ≤ ENNReal.ofReal (Real.exp (-u)/(Z.length:ℝ)) :=
    randBall_stage_fail_bound d hd γ u y ord hu ξ P hP (tests.take j) (Q j)
      (List.getElem_mem j.isLt)
  refine ((measure_mono hsub).trans (measure_iUnion_le D)).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _j : Fin tests.length, ENNReal.ofReal (Real.exp (-u)/(Z.length:ℝ)) :=
      Finset.sum_le_sum (fun j _ => hb j)
    _ = ENNReal.ofReal (Real.exp (-u)) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hl]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hR : (Z.length : ℝ) ≠ 0 := by exact_mod_cast hnZ.ne'
      field_simp [hR]

/-- Exact second error guarantee in Theorem D.2. -/
theorem randBall_false_rejection {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u : ℝ) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hall : ∀ p, p ∈ ord) (hy : IsBallCover d γ y) (hu : 0 < u)
    (P : Instance ι) (hP : IsPositive d γ P) :
    ((randBall d γ u y ord).μξ.prod (streamLaw P))
      {p | ¬ (randBall d γ u y ord).Accepts p.1 p.2} ≤ ENNReal.ofReal (2*Real.exp (-u)) := by
  classical
  let T := randBall d γ u y ord
  letI : IsProbabilityMeasure T.μξ := randBall_private_probability d γ u y ord hu.le
  let S := (ι × ι) → Bool
  let bad : Set S := {ξ | randBallSelected d γ u y ord ξ = []}
  have hm : MeasurableSet bad := Set.to_countable bad |>.measurableSet
  let E : Set (S × Tape ι) := {p | ¬ T.Accepts p.1 p.2}
  let e := ENNReal.ofReal (Real.exp (-u))
  have hg (s : S) (hs : s ∉ bad) : (streamLaw P) ((fun o : Tape ι => (s,o)) ⁻¹' E) ≤ e :=
    randBall_fixed_seed_positive d hd γ u y ord hu s P hP hs
  have hemi : T.μξ bad ≤ e := by
    let i : ι := Classical.choice inferInstance
    refine (measure_mono (μ:=T.μξ) (t:={ξ | ∀ p ∈ randBallSelected d γ u y ord ξ,
      ¬ (d i p.1 ≤ d p.1 p.2)}) ?_).trans (randBall_no_cover_has_small_mass d γ u y ord hall hy hu i)
    intro ξ hξ p hp
    exact (List.not_mem_nil (hξ ▸ hp)).elim
  have h := finiteSeed_error_split T.μξ (streamLaw P) bad hm E
    (randBall_accepts_measurable d γ u y ord).compl e e hemi hg
  have he : e+e = ENNReal.ofReal (2*Real.exp (-u)) := by
    dsimp [e]
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]
  exact h.trans_eq he

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- Count a nonnegative function of the fresh sample table at the one time a
prefix trigger occurs, with zero contribution if it never occurs. The two
indices are exact physical time and the vector of used coordinates. -/
noncomputable def triggerCharge {ι : Type} [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (Q : ℕ → List (ι × ℝ) → Prop) (f : Tape ι → ℝ≥0∞)
    (ω : Tape ι) : ℝ≥0∞ :=
  ∑' p : ℕ × (ι → ℕ),
    ({w | consumedVector (T.hist ξ w p.1) = p.2 ∧ Q p.1 (T.hist ξ w p.1)} : Set (Tape ι)).indicator
      (fun w => f (afterVector p.2 w)) ω

theorem triggerCharge_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (Q : ℕ → List (ι × ℝ) → Prop) (f : Tape ι → ℝ≥0∞)
    (hf : Measurable f)
    (hG : ∀ (n : ℕ) (m : ι → ℕ), MeasurableSet {w : Tape ι |
      consumedVector (T.hist ξ w n) = m ∧ Q n (T.hist ξ w n)}) :
    Measurable (triggerCharge T ξ Q f) :=
  Measurable.tsum (fun p => (hf.comp (afterVector_measurable p.2)).indicator (hG p.1 p.2))

theorem triggerCharge_ge_on_gate {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (Q : ℕ → List (ι × ℝ) → Prop) (f : Tape ι → ℝ≥0∞)
    (ω : Tape ι) (n : ℕ) (hn : Q n (T.hist ξ ω n)) :
    f (afterVector (consumedVector (T.hist ξ ω n)) ω) ≤ triggerCharge T ξ Q f ω := by
  classical
  unfold triggerCharge
  let m := consumedVector (T.hist ξ ω n)
  have hm : ω ∈ {w : Tape ι | consumedVector (T.hist ξ w n) = m ∧ Q n (T.hist ξ w n)} := ⟨rfl,hn⟩
  have h := ENNReal.le_tsum (f := fun p : ℕ × (ι → ℕ) =>
    ({w : Tape ι | consumedVector (T.hist ξ w p.1) = p.2 ∧ Q p.1 (T.hist ξ w p.1)}).indicator
      (fun w => f (afterVector p.2 w)) ω) (n,m)
  change ({w : Tape ι | consumedVector (T.hist ξ w n) = m ∧ Q n (T.hist ξ w n)}).indicator
      (fun w => f (afterVector m w)) ω ≤ _ at h
  rw [indicator_of_mem hm] at h
  exact h

theorem lintegral_triggerCharge_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (P : Instance ι)
    (Q : ℕ → List (ι × ℝ) → Prop) (f : Tape ι → ℝ≥0∞) (hf : Measurable f)
    (hG : ∀ (n : ℕ) (m : ι → ℕ), MeasurableSet {w : Tape ι |
      consumedVector (T.hist ξ w n) = m ∧ Q n (T.hist ξ w n)})
    (hdisj : Pairwise (Disjoint on (fun n : ℕ => {ω : Tape ι | Q n (T.hist ξ ω n)}))) :
    ∫⁻ ω, triggerCharge T ξ Q f ω ∂(streamLaw P) ≤ ∫⁻ ω, f ω ∂(streamLaw P) := by
  classical
  let μ := streamLaw P
  let G (p : ℕ × (ι → ℕ)) : Set (Tape ι) :=
    {w | consumedVector (T.hist ξ w p.1) = p.2 ∧ Q p.1 (T.hist ξ w p.1)}
  let F (p : ℕ × (ι → ℕ)) := (G p).indicator (fun w => f (afterVector p.2 w))
  have hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => P.law j)
      (fun _ _ => measurable_id)
  have hmap (p : ℕ × (ι → ℕ)) :
      (μ.restrict (G p)).map (afterVector p.2) = μ (G p) • μ := by
    ext E hE
    rw [Measure.map_apply (afterVector_measurable p.2) hE,
      Measure.restrict_apply (afterVector_measurable p.2 hE), Set.inter_comm, Measure.smul_apply]
    have h := vector_gate_factor_on_tape T ξ μ hind p.2 p.1 (Q p.1) E hE (hG p.1 p.2)
    change μ (G p ∩ afterVector p.2 ⁻¹' E) = μ (G p) * μ (afterVector p.2 ⁻¹' E) at h
    rw [h, ← Measure.map_apply (afterVector_measurable p.2) hE, afterVector_map_streamLaw P]
    rfl
  have H (p : ℕ × (ι → ℕ)) : ∫⁻ w, F p w ∂μ = μ (G p) * ∫⁻ w, f w ∂μ := by
    unfold F
    rw [lintegral_indicator (hG p.1 p.2), ← lintegral_map hf (afterVector_measurable p.2),
      hmap p, lintegral_smul_measure]
    rfl
  have hpair : Pairwise (Disjoint on G) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro ω hp hq
    by_cases h : p.1 = q.1
    · have h' : p.2 = q.2 :=
        hp.1.symm.trans (by rw [h]; exact hq.1)
      exact hpq (Prod.ext h h')
    · exact Set.disjoint_left.mp (hdisj h) hp.2 hq.2
  have hsum : (∑' p, μ (G p)) ≤ 1 := by
    rw [← measure_iUnion hpair (fun p => hG p.1 p.2), ← measure_univ (μ:=μ)]
    exact measure_mono (subset_univ _)
  change ∫⁻ ω, ∑' p, F p ω ∂μ ≤ _
  rw [lintegral_tsum (f:=F) (μ:=μ) (fun p => ((hf.comp (afterVector_measurable p.2)).indicator
    (hG p.1 p.2)).aemeasurable)]
  simp_rw [H]
  rw [ENNReal.tsum_mul_right]
  rw [mul_comm]
  exact (mul_le_mul_right hsum (∫⁻ w, f w ∂μ)).trans_eq (mul_one _)

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

noncomputable def stageLength {ι : Type} (q : Test ι) (xs : List ℝ) : ℕ :=
  (firstCrossing q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 xs).getD q.2.2.2.2

/-- Each visited stage accounts for at most its charge. Induct on the controller
rather than the arm labels, since different tests can read the same arm. -/
theorem seqConsumed_le_sum_charges {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (b : Bool) (hs : seqStatus tests xs = Sum.inr b) (F : ℕ → ℝ≥0∞)
    (hF : ∀ (L R : List (Test ι)) (q : Test ι), tests = L ++ q :: R →
      seqStatus L xs = Sum.inr true →
      let k := seqConsumed L xs
      k + stageLength q (xs.drop k) ≤ xs.length →
      (stageLength q (xs.drop k) : ℝ≥0∞) ≤ F L.length) :
    (seqConsumed tests xs : ℝ≥0∞) ≤ ∑ j ∈ Finset.range tests.length, F j := by
  classical
  induction tests generalizing xs F with
  | nil => simp [seqConsumed]
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    cases hf : firstCrossing a η β N xs with
    | none =>
      change (match firstCrossing a η β N xs with
        | some m => seqStatus qs (xs.drop m)
        | none => if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at hs
      rw [hf] at hs
      change (if N ≤ xs.length then Sum.inr false else Sum.inl j) = Sum.inr b at hs
      have hN : N ≤ xs.length := by
        by_contra ht
        rw [if_neg ht] at hs
        cases hs
      have h0 := hF [] qs (j,a,η,β,N) rfl rfl (by simpa [seqConsumed,stageLength,hf] using hN)
      simp only [List.length_nil,seqConsumed,List.drop_zero,stageLength,hf,Option.getD_none] at h0
      rw [seqConsumed,hf,min_eq_left hN,List.length_cons,Finset.sum_range_succ']
      exact h0.trans (by simp)
    | some m =>
      rw [seqStatus_cons_crossing j a η β N _ _ m hf] at hs
      have hm := (firstCrossing_some_certificate a η β N m xs hf).2.1
      have h0 := hF [] qs (j,a,η,β,N) rfl rfl (by simpa [seqConsumed,stageLength,hf] using hm)
      simp only [List.length_nil,seqConsumed,List.drop_zero,stageLength,hf,Option.getD_some] at h0
      have hr := ih (xs.drop m) hs (fun k => F (k+1)) (by
        intro L R q' hq hL
        dsimp only
        intro hcap
        have hpre : seqStatus ((j,a,η,β,N)::L) xs = Sum.inr true := by
          rwa [seqStatus_cons_crossing j a η β N _ _ m hf]
        have hx := hF ((j,a,η,β,N)::L) R q' (by simp only [List.cons_append,hq]) hpre
        simp only [seqConsumed,hf,List.drop_drop,List.length_cons] at hx
        have hc : m + seqConsumed L (xs.drop m) +
            stageLength q' (xs.drop (m+seqConsumed L (xs.drop m))) ≤ xs.length := by
          rw [← List.drop_drop]
          simp only [List.length_drop] at hcap
          omega
        simpa only [List.drop_drop,Nat.add_comm] using hx (by simpa only [Nat.add_comm] using hc))
      rw [seqConsumed,hf,List.length_cons,Finset.sum_range_succ',Nat.cast_add]
      simpa only [add_comm] using add_le_add h0 hr

theorem randBall_stop_le_consumed {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι)
    (hn : randBallSelected d γ u y ord ξ ≠ []) (t : ℕ) (b : Bool)
    (hs : seqStatus (randBallTests d γ u y ord ξ)
      (((randBall d γ u y ord).hist ξ ω t).map Prod.snd) = Sum.inr b) :
    (randBall d γ u y ord).stopTime ξ ω ≤
      (seqConsumed (randBallTests d γ u y ord ξ)
        (((randBall d γ u y ord).hist ξ ω t).map Prod.snd) : ℕ∞) := by
  let T := randBall d γ u y ord
  let H := T.hist ξ ω t
  let L := randBallTests d γ u y ord ξ
  let k := seqConsumed L (H.map Prod.snd)
  have hk : k ≤ H.length := by simpa [k] using seqConsumed_le_length L (H.map Prod.snd)
  have hpre := seqStatus_terminal_at_consumed L (H.map Prod.snd) b hs
  change seqStatus L ((H.map Prod.snd).take k) = Sum.inr b at hpre
  rw [← List.map_take,hist_take_eq_hist T ξ ω t k hk] at hpre
  have he : T.next ξ (T.hist ξ ω k) = none := by
    change (randBall d γ u y ord).next ξ (T.hist ξ ω k) = none
    rw [randBall_next_exact d γ u y ord ξ (T.hist ξ ω k),if_neg hn]
    rw [hpre]
    rfl
  change T.stopTime ξ ω ≤ (k : ℕ∞)
  exact iInf_le_of_le k (iInf_le_of_le he le_rfl)

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

noncomputable def cappedStageCost {ι : Type} (q : Test ι) (ω : Tape ι) : ℝ≥0∞ :=
  ((min (q.2.2.2.2 : ℕ∞) (oneStreamTime q.2.2.1 q.2.1 q.2.2.2.1 (ω q.1)) : ℕ∞) : ℝ≥0∞)

theorem cappedStageCost_measurable {ι : Type} (q : Test ι) : Measurable (cappedStageCost q) := by
  unfold cappedStageCost
  simp only [ENat.toENNReal_min]
  exact measurable_const.min ((oneStreamTime_measurable _ _ _).comp
    (measurable_pi_apply q.1 : Measurable (fun ω : Tape ι => ω q.1)))

/-- The measured stage length is the capped hitting time on its exact unread
stream, for a stage whose full observed block is available. -/
theorem randBall_charge_stage {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι) (t : ℕ)
    (L R : List (Test ι)) (q : Test ι)
    (hn : randBallSelected d γ u y ord ξ ≠ [])
    (heq : randBallTests d γ u y ord ξ = L ++ q :: R) :
    let T := randBall d γ u y ord
    let h := T.hist ξ ω t
    let obs := h.map Prod.snd
    let k := seqConsumed L obs
    let n := stageLength q (obs.drop k)
    seqStatus L obs = Sum.inr true → k+n ≤ obs.length →
    (n : ℝ≥0∞) ≤ triggerCharge T ξ (prefixFirstSuccess L) (cappedStageCost q) ω := by
  classical
  intro T h obs k n hs hkn
  rcases q with ⟨j,a,η,β,N⟩
  let xs := obs.drop k
  have hk : k ≤ h.length := by simpa [k,obs] using seqConsumed_le_length L obs
  have hlen : k+n ≤ h.length := by simpa [obs] using hkn
  have hb := seqSuccess_first_at_consumed L h hs
  have htake := hist_take_eq_hist T ξ ω t k hk
  change prefixFirstSuccess L k (h.take k) at hb
  rw [htake] at hb
  have hstage : n ≤ N ∧
      (∀ s, 1 ≤ s → s < n → oneStreamStat η a (fun k => xs.getD k 0) s < β) ∧
      (n = N ∨ (1 ≤ n ∧ β ≤ oneStreamStat η a (fun k => xs.getD k 0) n)) ∧
      (∀ s < n, firstCrossing a η β N (xs.take s) = none) := by
    cases hf : firstCrossing a η β N xs with
    | none =>
      have he : n = N := by simp [n,stageLength,xs,hf]
      have hN : N ≤ xs.length := by
        simp only [xs,List.length_drop,obs,List.length_map]
        omega
      refine ⟨he.le,fun s hs hs' => ?_,Or.inl he,fun s _ =>
        firstCrossing_none_take a η β N xs s hf⟩
      exact firstCrossing_none_certificate a η β N xs hN hf s hs (hs'.le.trans he.le)
    | some m =>
      have he : n = m := by simp [n,stageLength,xs,hf]
      obtain ⟨hmN,_,hprev,hm,hcross⟩ := firstCrossing_some_certificate a η β N m xs hf
      refine ⟨he.le.trans hmN,fun s hs hs' => hprev s hs (hs'.trans_le he.le),
        Or.inr ⟨hm.trans he.ge,he.symm ▸ hcross⟩,fun s hs => ?_⟩
      rw [firstCrossing_take a η β N xs m s hf,if_neg (Nat.not_le.mpr (hs.trans_le he.le))]
  obtain ⟨hnN,hprev,hend,hnocross⟩ := hstage
  have hlabels (s : ℕ) (hsn : s < n) (hv : k+s < h.length) : h[k+s].1 = j := by
    have hr := hist_replay_label T ξ ω t (k+s) hv
    change (randBall d γ u y ord).next ξ (h.take (k+s)) = some h[k+s].1 at hr
    rw [randBall_next_exact d γ u y ord ξ (h.take (k+s)),if_neg hn,heq] at hr
    have hprefix : seqStatus L (obs.take k) = Sum.inr true :=
      seqStatus_terminal_at_consumed L obs true hs
    have hpre' : seqStatus L ((obs.take (k+s)).take k) = Sum.inr true := by
      rwa [List.take_take,min_eq_left (Nat.le_add_right _ _)]
    obtain ⟨hs',hc'⟩ := seqSuccess_stable_of_take L (obs.take (k+s)) k hpre'
    have hlen' : seqConsumed L (obs.take k) = k :=
      (seqSuccess_stable_of_take L obs k hprefix).2.symm
    rw [List.take_take,min_eq_left (Nat.le_add_right _ _),hlen'] at hc'
    rw [List.map_take,seqStatus_append_stages,hs'] at hr
    change (seqStatus ((j,a,η,β,N)::R) ((obs.take (k+s)).drop (seqConsumed L (obs.take (k+s))))).elim
      some (fun _ => none) = some h[k+s].1 at hr
    rw [hc',List.drop_take,Nat.add_sub_cancel_left] at hr
    change (seqStatus ((j,a,η,β,N)::R) (xs.take s)).elim some (fun _ => none) = _ at hr
    have hp := seqStatus_cons_pending j a η β N R _ (hnocross s hsn) (by simp; omega)
    rw [hp] at hr
    exact (Option.some.inj hr).symm
  let shifted (s : ℕ) := ω j (streamCount j (T.hist ξ ω k)+s)
  have he (m : ℕ) (hm : m ≤ n) :
      oneStreamStat η a (fun s => xs.getD s 0) m = oneStreamStat η a shifted m := by
    have hs' := oneStreamStat_hist_tail T ξ ω t j k m η a
      (by change k+m ≤ h.length; omega) (fun s hs hv => hlabels s (hs.trans_le hm) hv)
    rw [List.map_drop] at hs'
    change oneStreamStat η a (fun s => xs.getD s 0) m =
      oneStreamStat η a (fun s => ω j (streamCount j (h.take k)+s)) m at hs'
    rw [htake] at hs'
    exact hs'
  have hc : min (N : ℕ∞) (oneStreamTime η a β shifted) = (n : ℕ∞) := by
    apply capped_time_eq_of_certificate _ _ _ _ _ _ hnN
    · intro s hs hs'; rw [← he s hs'.le]; exact hprev s hs hs'
    · rcases hend with hcap | ⟨hpos,hcross⟩
      · exact Or.inl hcap
      · exact Or.inr ⟨hpos,he n le_rfl ▸ hcross⟩
  have hc' : cappedStageCost (j,a,η,β,N) (afterVector (consumedVector (T.hist ξ ω k)) ω) = (n : ℝ≥0∞) := by
    change ((min (N:ℕ∞) (oneStreamTime η a β shifted) : ℕ∞) : ℝ≥0∞) = _
    rw [hc]
    rfl
  rw [← hc']
  exact triggerCharge_ge_on_gate T ξ (prefixFirstSuccess L) (cappedStageCost (j,a,η,β,N)) ω k hb

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_stopTime_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) :
    Measurable (fun p : (randBall d γ u y ord).Ξ × Tape ι =>
      ((randBall d γ u y ord).stopTime p.1 p.2 : ℝ≥0∞)) := by
  let T := randBall d γ u y ord
  apply measurable_stopTime_of_fixed_paths T
  intro qs q
  exact (by simpa only [fixedHistory_slots,slottedTrace] using
    (randBall_hasBorelTrace d γ u y ord (T.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)).1 q)

theorem randBall_stopTime_le_charges {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι) :
    let T := randBall d γ u y ord
    let tests := randBallTests d γ u y ord ξ
    (T.stopTime ξ ω : ℝ≥0∞) ≤ ∑ j : Fin tests.length,
      triggerCharge T ξ (prefixFirstSuccess (tests.take j)) (cappedStageCost tests[j]) ω := by
  classical
  intro T tests
  by_cases hn : randBallSelected d γ u y ord ξ = []
  · have hn0 : T.next ξ (T.hist ξ ω 0) = none := by
      change (randBall d γ u y ord).next ξ (T.hist ξ ω 0) = none
      rw [randBall_next_exact d γ u y ord ξ (T.hist ξ ω 0),if_pos hn]
    have h0 : T.stopTime ξ ω ≤ (0 : ℕ∞) :=
      iInf_le_of_le 0 (iInf_le_of_le hn0 le_rfl)
    have h0r : (T.stopTime ξ ω : ℝ≥0∞) ≤ 0 := by
      simpa only [ENat.toENNReal_zero] using ENat.toENNReal_strictMono.monotone h0
    exact h0r.trans bot_le
  have hnstop : ∃ t, T.next ξ (T.hist ξ ω t) = none := by
    by_contra hc
    apply randBall_stops_every_input d γ u y ord ξ ω
    have H (t : ℕ) : ¬ T.next ξ (T.hist ξ ω t) = none := fun h => hc ⟨t,h⟩
    change T.stopTime ξ ω = ⊤
    simp [Tester.stopTime,H]
  obtain ⟨t,ht⟩ := hnstop
  let h := T.hist ξ ω t
  change (randBall d γ u y ord).next ξ h = none at ht
  rw [randBall_next_exact d γ u y ord ξ h,if_neg hn] at ht
  have he : ∃ b, seqStatus tests (h.map Prod.snd) = Sum.inr b := by
    change (seqStatus tests (h.map Prod.snd)).elim some (fun _ => none) = none at ht
    cases hh : seqStatus tests (h.map Prod.snd) with
    | inl j => rw [hh] at ht; cases ht
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := he
  let W (j : Fin tests.length) : ℝ≥0∞ :=
    triggerCharge T ξ (prefixFirstSuccess (tests.take j)) (cappedStageCost tests[j]) ω
  let F (k : ℕ) : ℝ≥0∞ := if hk : k < tests.length then W ⟨k,hk⟩ else 0
  have hf : (seqConsumed tests (h.map Prod.snd) : ℝ≥0∞) ≤ ∑ j ∈ Finset.range tests.length,F j := by
    refine seqConsumed_le_sum_charges tests (h.map Prod.snd) b hb F ?_
    intro L R q hLR hL
    dsimp only
    intro hcap
    have hj : L.length < tests.length := by simp [hLR]
    have htake : tests.take L.length = L := by simp [hLR]
    have hget : tests[L.length] = q := by
      have hh := List.getElem_append_right (as:=L) (bs:=q::R) (i:=L.length) le_rfl
        (h₂ := by simpa [hLR] using hj)
      simp only [Nat.sub_self,List.getElem_cons_zero] at hh
      have ho : tests[L.length]? = some q := by
        rw [hLR,List.getElem?_eq_getElem (by simpa [hLR] using hj),hh]
      rw [List.getElem?_eq_getElem hj] at ho
      exact Option.some.inj ho
    have hbridge := randBall_charge_stage d γ u y ord ξ ω t L R q hn hLR hL hcap
    rw [show F L.length = W ⟨L.length,hj⟩ by exact dif_pos hj]
    change _ ≤ triggerCharge T ξ (prefixFirstSuccess (tests.take L.length))
        (cappedStageCost tests[L.length]) ω
    rw [htake,hget]
    exact hbridge
  have ht' := randBall_stop_le_consumed d γ u y ord ξ ω hn t b hb
  have ht'' : (T.stopTime ξ ω : ℝ≥0∞) ≤ (seqConsumed tests (h.map Prod.snd) : ℝ≥0∞) := by
    exact ENat.toENNReal_strictMono.monotone ht'
  refine ht''.trans (hf.trans_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range F tests.length]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact dif_pos j.isLt

noncomputable def selectedGapWeight {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (ι × ι) → Bool) : ℝ≥0∞ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
    ({ξ' | p ∈ randBallSelected d γ u y ord ξ'} : Set ((ι × ι) → Bool)).indicator
      (fun _ => ENNReal.ofReal (((γ-d p.1 p.2)^2)⁻¹)) ξ

theorem randBall_fixed_seed_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u : ℝ) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hnd : ord.Nodup) (hu : 0 < u)
    (ξ : (randBall d γ u y ord).Ξ) (P : Instance ι) (hP : IsPositive d γ P) :
    ∫⁻ ω, ((randBall d γ u y ord).stopTime ξ ω : ℝ≥0∞) ∂(streamLaw P) ≤
      ENNReal.ofReal (2*(u+γ)) * selectedGapWeight d γ u y ord ξ := by
  classical
  let T := randBall d γ u y ord
  let S := randBallSelected d γ u y ord ξ
  let tests := randBallTests d γ u y ord ξ
  let W (j : Fin tests.length) (ω : Tape ι) : ℝ≥0∞ :=
    triggerCharge T ξ (prefixFirstSuccess (tests.take j)) (cappedStageCost tests[j]) ω
  have hW (j : Fin tests.length) : Measurable (W j) :=
    triggerCharge_measurable T ξ _ _ (cappedStageCost_measurable _)
      (fun n => (randBall_fixed_stage_measurable d γ u y ord ξ (tests.take j) n).2)
  have hcharge (j : Fin tests.length) :
      ∫⁻ ω, W j ω ∂(streamLaw P) ≤ ∫⁻ ω, cappedStageCost tests[j] ω ∂(streamLaw P) :=
    lintegral_triggerCharge_le T ξ P _ _ (cappedStageCost_measurable _)
      (fun n => (randBall_fixed_stage_measurable d γ u y ord ξ (tests.take j) n).2)
      (prefixFirstSuccess_disjoint T ξ (tests.take j))
  let C := ENNReal.ofReal (2*(u+γ))
  let w (p : ι × ι) := ENNReal.ofReal (((γ-d p.1 p.2)^2)⁻¹)
  have hl : tests.length = S.length := List.length_map _
  let idx (j : Fin tests.length) : ι × ι := S[j.val]'(by rw [← hl]; exact j.isLt)
  have hrad (p : ι × ι) (hp : p ∈ S) : d p.1 p.2 < γ := by
    change p ∈ randBallSelected d γ u y ord ξ at hp
    unfold randBallSelected at hp
    have hh := (of_decide_eq_true (List.mem_filter.mp hp).2).2
    unfold randBallProb at hh
    split at hh
    · rename_i h; exact h.1
    · linarith
  have hi (j : Fin tests.length) :
      (∫⁻ ω, cappedStageCost tests[j] ω ∂(streamLaw P)) ≤ C * w (idx j) := by
    let p := idx j
    have hp : p ∈ S := List.getElem_mem (by rw [←hl]; exact j.isLt)
    let a := d p.1 p.2
    let η := γ-a
    have hη : 0 < η := sub_pos.mpr (hrad p hp)
    have ha : 0 ≤ a := by
      have H := hd.2.2 p.1 p.2 p.1
      rw [hd.1 p.1, ← hd.2.1 p.1 p.2] at H
      exact le_of_add_le_add_left (by linarith : 0 + 0 ≤ 0 + d p.1 p.2)
    let g (xs : ℕ → ℝ) : ℝ≥0∞ := (oneStreamTime η a u xs : ℝ≥0∞)
    let f (ω : Tape ι) := ω p.1
    have hm : Measurable f := measurable_pi_apply p.1
    have hq : tests[j] = (p.1,a,η,u,⌈32*(η^2)⁻¹*(u+Real.log (S.length:ℝ))⌉₊) := by
      change (S.map _)[j.val] = _
      rw [List.getElem_map]
    calc
      _ ≤ ∫⁻ ω, g (f ω) ∂(streamLaw P) := by
        apply lintegral_mono
        intro ω
        rw [hq]
        exact ENat.toENNReal_strictMono.monotone (min_le_right _ _)
      _ ≤ ENNReal.ofReal (2*(u+η)/η^2) := by
        rw [← lintegral_map (oneStreamTime_measurable η a u) hm]
        unfold streamLaw
        rw [show f = Function.eval p.1 by rfl, Measure.infinitePi_map_eval]
        exact (randBall_iid_one_stream_bounds P p.1 a η u ha hη hu).2.2 (by dsimp [η]; linarith [hP.2 p.1])
      _ ≤ C*w p := by
        change ENNReal.ofReal (2*(u+η)/η^2) ≤ ENNReal.ofReal (2*(u+γ))*ENNReal.ofReal ((η^2)⁻¹)
        have hγ : 0 ≤ γ := by dsimp [η] at hη; linarith
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by dsimp [η]; linarith) (by positivity)
  have hnodup : S.Nodup := hnd.filter _
  have hind :
      (∑ j : Fin tests.length, w (idx j)) =
        selectedGapWeight d γ u y ord ξ := by
    have hlist : (∑ j : Fin tests.length, w (idx j)) =
        (S.map w).sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simpa only [List.length_ofFn,List.length_map] using hl
      · intro n h1 h2
        simp [idx]
    rw [hlist, ← List.sum_toFinset w hnodup]
    unfold selectedGapWeight
    have hh : S.toFinset = (Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ)).filter
        (fun p => p ∈ S) := by
      ext p
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,true_and]
      exact ⟨fun hp => ⟨hrad p hp,hp⟩,And.right⟩
    rw [hh, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    let s : (ι × ι) → Bool := ξ
    let A : Set ((ι × ι) → Bool) := {ξ' | p ∈ randBallSelected d γ u y ord ξ'}
    change (if p ∈ S then w p else 0) = A.indicator (fun _ => w p) s
    by_cases hp : p ∈ S
    · have hp' : s ∈ A := hp
      rw [if_pos hp, indicator_of_mem hp']
    · have hp' : s ∉ A := hp
      rw [if_neg hp, indicator_of_notMem hp']

  calc
    _ ≤ ∫⁻ ω, ∑ j : Fin tests.length,W j ω ∂(streamLaw P) :=
      lintegral_mono (randBall_stopTime_le_charges d γ u y ord ξ)
    _ = ∑ j : Fin tests.length, ∫⁻ ω, W j ω ∂(streamLaw P) :=
      lintegral_finsetSum _ (fun j _ => hW j)
    _ ≤ ∑ j : Fin tests.length,C*w (idx j) :=
      Finset.sum_le_sum (fun j _ => (hcharge j).trans (hi j))
    _ = _ := by rw [← Finset.mul_sum,hind]

theorem randBall_expected_cost {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u : ℝ) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hnd : ord.Nodup) (hall : ∀ p, p ∈ ord)
    (hy : IsBallCover d γ y) (hu : 0 < u)
    (P : Instance ι) (hP : IsPositive d γ P) :
    ∫⁻ p, ((randBall d γ u y ord).stopTime p.1 p.2 : ℝ≥0∞)
        ∂((randBall d γ u y ord).μξ.prod (streamLaw P)) ≤
      ENNReal.ofReal (2*u*(u+γ)*ballCoverCost d γ y) := by
  classical
  let T := randBall d γ u y ord
  let S := (ι × ι) → Bool
  let μ : Measure S := T.μξ
  let f (s : S) := selectedGapWeight d γ u y ord s
  have hm : Measurable f := by
    exact Measurable.of_discrete
  let C := ENNReal.ofReal (2*(u+γ))
  have hg (s : S) : (∫⁻ ω, (T.stopTime s ω : ℝ≥0∞) ∂(streamLaw P)) ≤ C*f s :=
    randBall_fixed_seed_cost d hd γ u y ord hnd hu s P hP
  rw [lintegral_prod _ (randBall_stopTime_measurable d γ u y ord).aemeasurable]
  have hγ : 0 ≤ γ := by
    let i : ι := Classical.choice inferInstance
    obtain ⟨_,hcov⟩ := hy
    by_contra! h
    have hnone : Finset.univ.filter (fun p : ι × ι =>
        d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _
      have hn := hd.2.2 p.1 p.2 p.1
      rw [hd.1 p.1, ← hd.2.1 p.1 p.2] at hn
      intro hp
      linarith [hp.1]
    have hh := hcov i
    rw [hnone,Finset.sum_empty] at hh
    norm_num at hh
  calc
    _ ≤ ∫⁻ s, C*f s ∂μ := lintegral_mono hg
    _ = C * ∫⁻ s, f s ∂μ := lintegral_const_mul C hm
    _ ≤ C * ENNReal.ofReal (u*ballCoverCost d γ y) := by
      gcongr
      exact randBall_selected_weight_mean d γ u y ord hall hy hu.le
    _ = _ := by
      dsimp [C]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end MetricMinTest.Supplement
end

open MetricMinTest MetricMinTest.Supplement MeasureTheory
open scoped ENNReal BigOperators

theorem solution {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (y : ι × ι → ℝ)
    (hy : IsBallCover d γ y) (u : ℝ) (hu : 0 < u) (ord : List (ι × ι)) (hnodup : ord.Nodup)
    (hall : ∀ p, p ∈ ord) :
    (∀ P : Instance ι, InClass d P → IsViolating P →
      ((randBall d γ u y ord).μξ.prod (streamLaw P))
          {p | (randBall d γ u y ord).Accepts p.1 p.2} ≤
        ENNReal.ofReal (2 * Real.exp (-u))) ∧
    (∀ P : Instance ι, IsPositive d γ P →
      ((randBall d γ u y ord).μξ.prod (streamLaw P))
          {p | ¬ (randBall d γ u y ord).Accepts p.1 p.2} ≤
        ENNReal.ofReal (2 * Real.exp (-u))) ∧
    (∀ P : Instance ι, IsPositive d γ P →
      ∫⁻ p, (((randBall d γ u y ord).stopTime p.1 p.2 : ℕ∞) : ENNReal)
          ∂((randBall d γ u y ord).μξ.prod (streamLaw P)) ≤
        ENNReal.ofReal (2 * u * (u + γ) * ballCoverCost d γ y)) ∧
    (∀ ξ ω, (randBall d γ u y ord).stopTime ξ ω ≠ ⊤) := by
  exact ⟨randBall_false_acceptance d hd γ u y ord hall hy hu,
    randBall_false_rejection d hd γ u y ord hall hy hu,
    fun P hP => randBall_expected_cost d hd γ u y ord hnodup hall hy hu P hP,
    randBall_stops_every_input d γ u y ord⟩

#print axioms solution
