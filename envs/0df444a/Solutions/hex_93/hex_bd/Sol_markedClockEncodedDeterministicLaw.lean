-- Prove2me | solution 1 for markedClockEncodedDeterministicLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:50:41.470372+00:00
-- url     : https://prove2.me/submissions/5e84f574-8c11-431d-b93c-02bc7df7d139

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_4d.hex_62.Thm_AvramDividend_Classical_piPathMeasure_eq_of_finite_cylinder_masses
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.Stopping
import Theorems.hex_cb.hex_65.Thm_Kyprianou_Ch03_strongMarkovFiniteStoppedEventMeasV1
import Theorems.hex_88.hex_95.Thm_Kyprianou_Ch03_strongMarkovCountableFibreFactorV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Theorems.hex_0c.hex_23.Thm_Kyprianou_Ch03_strongMarkovFiniteVectorLawLimitV1
import Theorems.hex_a4.hex_f3.Thm_AvramDividend_Classical_scaled_piPathMeasure_eq_of_finite_pushforwards
import Theorems.hex_6f.hex_f8.Thm_Kyprianou_Ch03_strongMarkovExtendedUpperGridV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Theorems.hex_55.hex_14.Thm_MeasureTheory_AnalyticSet_nullMeasurableSet
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.Floor
import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.NNReal.Basic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
theorem solution
    {Omega Z : Type} [MeasurableSpace Omega] [MeasurableSpace Z]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Z) [IsProbabilityMeasure Q]
    (pi : Z → Omega) (hpi : Measurable pi) (hmap : Measure.map pi Q = P)
    (X : NNReal → Omega → ℝ) (hX : ∀ t, Measurable (X t))
    (marks : Nat → Z → NNReal) (hm : ∀ i, Measurable (marks i))
    (N : NNReal → Z → Nat) (hN : ∀ t, Measurable (N t))
    (lam : ℝ)
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
      ENNReal.ofReal (Real.exp (-lam * (t : ℝ))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
      P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (G : NNReal → MeasurableSpace Z) (hG : ∀ t, G t ≤ (inferInstance : MeasurableSpace Z))
    (hJoint :
      ∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set ℝ)
        (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set Z),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Z (G t) B →
      Q {z | z ∈ B ∧ N t z = j ∧ (∀ i, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ N t z = j} * P {w | ∀ i, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i})) :
    let Y : NNReal → Z → (Sum NNReal Nat → ℝ) := fun t z =>
      Sum.elim (fun u => X (t+u) (pi z) - X t (pi z)) (fun i => ((marks (N t z + 1+i) z : NNReal) : ℝ))
    let Y₀ : Z → (Sum NNReal Nat → ℝ) := fun z =>
      Sum.elim (fun u => X u (pi z)) (fun i => ((marks (1+i) z : NNReal) : ℝ))
    (∀ s, Measurable (Y s)) ∧ Measurable Y₀ ∧
    ∀ s B, @MeasurableSet Z (G s) B →
      Measure.map (Y s) (Q.restrict B) = Q B • Measure.map Y₀ Q := by
  have markedClockLawSumPartition
      {Z : Type} [MeasurableSpace Z] (Q : Measure Z)
      (S E : Nat → Set Z) (hS : ∀ j, MeasurableSet (S j))
      (hE : ∀ j, MeasurableSet (E j))
      (hDis : Pairwise (Function.onFun Disjoint S))
      (hSub : ∀ j, E j ⊆ S j)
      (c : ENNReal) (hLaw : ∀ j, Q (E j) = Q (S j) * c) :
      Q (⋃ j, E j) = Q (⋃ j, S j) * c := by
    have hDisE : Pairwise (Function.onFun Disjoint E) := by
      intro i j hij
      exact (hDis hij).mono (hSub i) (hSub j)
    rw [measure_iUnion hDisE hE, measure_iUnion hDis hS]
    simp only [hLaw]
    exact ENNReal.tsum_mul_right
  have markedClockForgetCount
      {Z : Type} [MeasurableSpace Z] (Q : Measure Z)
      (N : Z → Nat) (hN : Measurable N)
      (B U : Set Z) (hB : MeasurableSet B) (hU : MeasurableSet U)
      (W : Nat → Set Z) (hW : ∀ j, MeasurableSet (W j)) (c : ENNReal)
      (h : ∀ j, Q {z | z ∈ B ∧ N z = j ∧ z ∈ U ∧ z ∈ W j} =
        Q {z | z ∈ B ∧ N z = j} * c) :
      Q {z | z ∈ B ∧ z ∈ U ∧ z ∈ W (N z)} = Q B * c := by
    let S : Nat → Set Z := fun j => {z | z ∈ B ∧ N z = j}
    let E : Nat → Set Z := fun j => S j ∩ (U ∩ W j)
    have hS (j : Nat) : MeasurableSet (S j) := hB.inter (hN (measurableSet_singleton j))
    have hE (j : Nat) : MeasurableSet (E j) := (hS j).inter (hU.inter (hW j))
    have hDis : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro z hi hj
      exact hij (hi.2.symm.trans hj.2)
    have hS_union : (⋃ j, S j) = B := by
      ext z
      simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hB', _⟩ => hB', fun hB' => ⟨_, hB', rfl⟩⟩
    have hE_union : (⋃ j, E j) = {z | z ∈ B ∧ z ∈ U ∧ z ∈ W (N z)} := by
      ext z
      simp only [Set.mem_iUnion, E, S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, ⟨hB', hj⟩, hU', hW'⟩
        exact ⟨hB', hU', hj.symm ▸ hW'⟩
      · rintro ⟨hB', hU', hW'⟩
        exact ⟨N z, ⟨hB', rfl⟩, hU', hW'⟩
    rw [← hE_union, ← hS_union]
    apply markedClockLawSumPartition Q S E hS hE hDis (fun _ => Set.inter_subset_left) c
    intro j
    have he : E j = {z | z ∈ B ∧ N z = j ∧ z ∈ U ∧ z ∈ W j} := by
      ext z
      simp only [E, S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [he]
    exact h j
  classical
  dsimp only
  let Y : NNReal → Z → (Sum NNReal Nat → ℝ) := fun t z =>
    Sum.elim (fun u => X (t+u) (pi z) - X t (pi z)) (fun i => ((marks (N t z + 1+i) z : NNReal) : ℝ))
  let Y₀ : Z → (Sum NNReal Nat → ℝ) := fun z =>
    Sum.elim (fun u => X u (pi z)) (fun i => ((marks (1+i) z : NNReal) : ℝ))
  have hY (s : NNReal) : Measurable (Y s) := by
    apply measurable_pi_iff.mpr
    intro p
    cases p with
    | inl u => exact ((hX _).sub (hX _)).comp hpi
    | inr i =>
      exact Kyprianou.Ch03.strongMarkovCountableFibreMeasurableV1 (N s)
        (Set.to_countable _) (fun j => hN s (measurableSet_singleton j))
        (fun j z => ((marks (j+1+i) z : NNReal) : ℝ))
        (fun j => measurable_subtype_coe.comp (hm _))
  have hY₀ : Measurable Y₀ := by
    apply measurable_pi_iff.mpr
    intro p
    cases p with
    | inl u => exact (hX _).comp hpi
    | inr i => exact measurable_subtype_coe.comp (hm _)
  change (∀ s, Measurable (Y s)) ∧ Measurable Y₀ ∧ _
  refine ⟨hY, hY₀, ?_⟩
  intro s B hB
  apply AvramDividend.Classical.piPathMeasure_eq_of_finite_cylinder_masses _ _ (measure_ne_top _ _)
  intro J C hC
  let k : Nat := Fintype.card J
  let e : Fin k ≃ J := (Fintype.equivFin J).symm
  let times : Fin k → NNReal := fun i => Sum.elim id (fun _ => 0) (e i).val
  let obs : Fin k → Set ℝ := fun i =>
    match (e i).val with
    | .inl u => C (.inl u)
    | .inr _ => Set.univ
  let m : Nat := J.sup (Sum.elim (fun _ => 0) Nat.succ)
  let A : Fin m → Set NNReal := fun i =>
    if (Sum.inr (i : Nat) : Sum NNReal Nat) ∈ J then
      (fun x : NNReal => (x : ℝ)) ⁻¹' C (.inr (i : Nat)) else Set.univ
  have hObs (i : Fin k) : MeasurableSet (obs i) := by
    have hp := (e i).property
    cases h : (e i).val with
    | inl u => exact (by simpa [obs, h] using hC _ (h ▸ hp))
    | inr j => simp [obs, h]
  have hA (i : Fin m) : MeasurableSet (A i) := by
    by_cases hi : (Sum.inr (i : Nat) : Sum NNReal Nat) ∈ J
    · simpa [A, hi] using (measurable_coe_nnreal_real (hC _ hi))
    · simp [A, hi]
  have hCyl : MeasurableSet (Set.pi (J : Set (Sum NNReal Nat)) C) :=
    MeasurableSet.pi (Finset.countable_toSet J) (fun i hi => hC i hi)
  have hSplit (x : NNReal → ℝ) (M : Nat → NNReal) :
      Sum.elim x (fun i => ((M i : NNReal) : ℝ)) ∈ Set.pi (J : Set (Sum NNReal Nat)) C ↔
      (∀ i, x (times i) ∈ obs i) ∧ (∀ i : Fin m, M i ∈ A i) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i
        have hp := h (e i).val (e i).property
        cases he : (e i).val with
        | inl u => simpa [times, obs, he] using hp
        | inr j => simp [obs, he]
      · intro i
        by_cases hi : (Sum.inr (i : Nat) : Sum NNReal Nat) ∈ J
        · simpa [A, hi] using h (.inr (i : Nat)) hi
        · simp [A, hi]
    · rintro ⟨hx, hm'⟩ j hj
      cases j with
      | inl u =>
        obtain ⟨i, hi⟩ := e.surjective ⟨Sum.inl u, hj⟩
        have he : (e i).val = Sum.inl u := congrArg Subtype.val hi
        simpa [times, obs, he] using hx i
      | inr i =>
        have hi : i < m := by
          have hle := Finset.le_sup (f := Sum.elim (fun _ => (0 : Nat)) Nat.succ) hj
          exact hle
        have hj' : (Sum.inr i : Sum NNReal Nat) ∈ J := hj
        change (M i : ℝ) ∈ C (Sum.inr i)
        simpa only [A, Fin.val_mk, if_pos hj', Set.mem_preimage] using hm' ⟨i, hi⟩
  let U : Set Omega := {w | ∀ i, X (times i) w ∈ obs i}
  let V : Set Z := {z | ∀ i, X (s+times i) (pi z) - X s (pi z) ∈ obs i}
  let W : Nat → Set Z := fun j => {z | ∀ i : Fin m, marks (j+1+i) z ∈ A i}
  have hU : MeasurableSet U := by
    have he : U = ⋂ i : Fin k, (X (times i)) ⁻¹' obs i := by ext w; simp [U]
    rw [he]
    exact MeasurableSet.iInter fun i => hX _ (hObs i)
  have hV : MeasurableSet V := by
    have he : V = ⋂ i : Fin k, (fun z => X (s+times i) (pi z) - X s (pi z)) ⁻¹' obs i := by
      ext z; simp [V]
    rw [he]
    exact MeasurableSet.iInter fun i => (((hX _).sub (hX _)).comp hpi) (hObs i)
  have hW (j : Nat) : MeasurableSet (W j) := by
    have he : W j = ⋂ i : Fin m, (marks (j+1+i)) ⁻¹' A i := by ext z; simp [W]
    rw [he]
    exact MeasurableSet.iInter fun i => hm _ (hA i)
  let c : ENNReal := P U * ∏ i : Fin m, Q {z | marks i z ∈ A i}
  have hForget := markedClockForgetCount Q (N s) (hN s) B V (hG s _ hB) hV W hW c (fun j => by
    simpa only [V, W, U, c, mul_assoc, Set.mem_ofPred_eq] using hJoint s j k m obs times A B hObs hA hB)
  have hOrig := Kyprianou.Ch06.WorkerC.irregularMarkedSuffixGeneratorIndependenceWithExp
    P Q pi hmap marks hm lam hExp hMarkPath hIID 0 m U hU (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ) A hA
  have hOrig' : Q (Y₀ ⁻¹' Set.pi (J : Set (Sum NNReal Nat)) C) = c := by
    have hbase : Q (pi ⁻¹' U) = P U := by rw [← Measure.map_apply hpi hU, hmap]
    have he : Y₀ ⁻¹' Set.pi (J : Set (Sum NNReal Nat)) C =
        {z | pi z ∈ U ∧ (∀ i : Fin m, marks (1+i) z ∈ A i)} := by
      ext z
      exact hSplit _ _
    rw [he]
    have he₁ : {z : Z | pi z ∈ U ∧ True} = pi ⁻¹' U := by ext z; simp
    simpa only [Set.mem_univ, forall_const, true_and, Nat.zero_add, he₁, hbase, c] using hOrig
  rw [Measure.map_apply (hY s) hCyl, Measure.restrict_apply ((hY s) hCyl),
    Measure.smul_apply, smul_eq_mul, Measure.map_apply hY₀ hCyl, hOrig']
  have he : Y s ⁻¹' Set.pi (J : Set (Sum NNReal Nat)) C ∩ B =
      {z | z ∈ B ∧ z ∈ V ∧ z ∈ W (N s z)} := by
    ext z
    have hs := hSplit (fun u => X (s+u) (pi z) - X s (pi z)) (fun i => marks (N s z + 1+i) z)
    change (Y s z ∈ Set.pi (J : Set (Sum NNReal Nat)) C ∧ z ∈ B) ↔
      z ∈ B ∧ z ∈ V ∧ z ∈ W (N s z)
    rw [and_comm, hs]
    rfl
  rw [he]
  exact hForget
