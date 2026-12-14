-- Prove2me | solution 1 for SwapSchur.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:42:45.941943+00:00
-- url     : https://prove2.me/submissions/20087751-0b45-4a19-ab19-42bad5a98fce

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset

private theorem partition_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) {f : Ω → I} [MeasurableSpace I] [MeasurableSingletonClass I]
    (hf : Measurable f) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ i, μ (A ∩ f ⁻¹' {i}) ≤ μ (B ∩ f ⁻¹' {i})) : μ A ≤ μ B := by
  have split (S : Set Ω) (hS : MeasurableSet S) : μ S = ∑' i, μ (S ∩ f ⁻¹' {i}) := by
    have hu : (⋃ i, S ∩ f ⁻¹' {i}) = S := by ext ω; simp
    conv_lhs => rw [← hu]
    rw [measure_iUnion]
    · intro i j hij
      refine Set.disjoint_left.mpr fun ω h₁ h₂ => hij ?_
      exact (Set.mem_singleton_iff.mp h₁.2).symm.trans (Set.mem_singleton_iff.mp h₂.2)
    · exact fun i => hS.inter (hf (measurableSet_singleton i))
  rw [split A hA, split B hB]
  exact ENNReal.tsum_le_tsum h

private theorem threshold_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (Y Z : Ω → ℕ) (C : Set Ω) (a : ℝ)
    (h : ∀ r : ℕ, μ (C ∩ {ω | r < Y ω}) ≤ μ C * μ {ω | r < Z ω}) :
    μ (C ∩ {ω | a < (Y ω : ℝ)}) ≤ μ C * μ {ω | a < (Z ω : ℝ)} := by
  by_cases ha : 0 ≤ a
  · simpa only [← Nat.floor_lt ha] using h ⌊a⌋₊
  · have all (W : Ω → ℕ) : {ω | a < (W ω : ℝ)} = Set.univ := by
      ext ω
      exact iff_true_intro ((lt_of_not_ge ha).trans_le (Nat.cast_nonneg _))
    rw [all Y, all Z, Set.inter_univ]
    simp

set_option maxHeartbeats 650000 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X Z : Fin n → Ω → ℕ) (hX : ∀ i, Measurable (X i)) (hZ : ∀ i, Measurable (Z i))
    (R : Fin n → ℝ) (hZind : iIndepFun Z μ)
    (hXZ : IndepFun (fun ω i => X i ω) (fun ω i => Z i ω) μ)
    (hG1 : ∀ i : Fin n, ∀ x : Fin n → ℕ, (∀ j, j < i → (x j : ℝ) ≤ R j) → ∀ r : ℕ,
      μ {ω | r < X i ω ∧ ∀ j, j < i → X j ω = x j} ≤
        μ {ω | r < Z i ω} * μ {ω | ∀ j, j < i → X j ω = x j})
    (T : ℝ) (_hT : 0 ≤ T) :
    μ {ω | T < ∑ i, (X i ω : ℝ) ∧ ∀ i, (X i ω : ℝ) ≤ R i} ≤
      μ {ω | T < ∑ i, (Z i ω : ℝ)} := by
  classical
  let P (k : ℕ) := univ.filter fun i : Fin n => i.val < k
  let Q (k : ℕ) := univ.filter fun i : Fin n => k ≤ i.val
  let H (k : ℕ) : Set Ω := {ω | T < (∑ i ∈ P k, (X i ω : ℝ)) + ∑ i ∈ Q k, (Z i ω : ℝ)
    ∧ ∀ i, i.val < k → (X i ω : ℝ) ≤ R i}
  have hH (k : ℕ) : MeasurableSet (H k) := by
    have hM (W : Fin n → Ω → ℕ) (hW : ∀ i, Measurable (W i)) (s : Finset (Fin n)) :
        Measurable (fun ω => ∑ i ∈ s, (W i ω : ℝ)) :=
      Finset.measurable_sum _ fun i _ => Measurable.of_discrete.comp (hW i)
    change MeasurableSet (_ ∩ _)
    refine (measurableSet_lt measurable_const ((hM _ hX _).add (hM _ hZ _))).inter ?_
    change MeasurableSet {ω | ∀ (i : Fin n), i.val < k → (X i ω : ℝ) ≤ R i}
    rw [show {ω | ∀ (i : Fin n), i.val < k → (X i ω : ℝ) ≤ R i} =
      ⋂ i : Fin n, {ω | i.val < k → (X i ω : ℝ) ≤ R i} by ext ω; simp]
    exact MeasurableSet.iInter fun (i : Fin n) => by
      by_cases hi : i.val < k
      · simpa [hi] using measurableSet_le (Measurable.of_discrete.comp (hX i) :
          Measurable fun ω => (X i ω : ℝ)) (measurable_const (a := R i))
      · simp [hi]
  have step (k : ℕ) (hk : k < n) : μ (H (k+1)) ≤ μ (H k) := by
    let i : Fin n := ⟨k, hk⟩
    let f (ω : Ω) (j : Fin n) := if j < i then X j ω else 0
    let g (ω : Ω) := ∑ j ∈ Q (k+1), Z j ω
    have hf : Measurable f := measurable_pi_lambda _ fun j => by
      by_cases hj : j < i <;> simp [f, hj, hX, measurable_const]
    have hg : Measurable g := Finset.measurable_sum _ fun j _ => hZ j
    have hgf : IndepFun g (Z i) μ := by
      rw [show g = ∑ j ∈ Q (k+1), Z j from by ext ω; simp [g]]
      apply hZind.indepFun_finsetSum_of_notMem hZ
      simp [Q, i]
    have ps : P (k+1) = insert i (P k) := by
      ext j
      simp only [P, mem_filter, mem_univ, true_and, mem_insert]
      have hj : j = i ↔ j.val = k := Fin.ext_iff
      omega
    have qs : Q k = insert i (Q (k+1)) := by
      ext j
      simp only [Q, mem_filter, mem_univ, true_and, mem_insert]
      have hj : j = i ↔ j.val = k := Fin.ext_iff
      omega
    have hiP : i ∉ P k := by simp [P, i]
    have hiQ : i ∉ Q (k+1) := by simp [Q, i]
    refine partition_le μ hf (hH _) (hH _) fun x => ?_
    let C := f ⁻¹' {x}
    have hCm : MeasurableSet C := hf (measurableSet_singleton _)
    refine partition_le μ hg ((hH _).inter hCm) ((hH _).inter hCm) fun z => ?_
    let D := g ⁻¹' {z}
    let a := T - (∑ j ∈ P k, (x j : ℝ)) - (z : ℝ)
    have hx (ω : Ω) (hω : ω ∈ C) (j : Fin n) (hj : j.val < k) : X j ω = x j := by
      have he : f ω = x := hω
      simpa [f, show j < i from hj] using congrFun he j
    by_cases hxcap : ∀ j : Fin n, j.val < k → (x j : ℝ) ≤ R j
    · let EX : Set Ω := {ω | a < (X i ω : ℝ)}
      let EZ : Set Ω := {ω | a < (Z i ω : ℝ)}
      have sub : (H (k+1) ∩ C) ∩ D ⊆ (C ∩ EX) ∩ D := by
        rintro ω ⟨⟨hω, hC⟩, hD⟩
        refine ⟨⟨hC, ?_⟩, hD⟩
        have hs : ∑ j ∈ P k, (X j ω : ℝ) = ∑ j ∈ P k, (x j : ℝ) :=
          sum_congr rfl fun j hj => congrArg Nat.cast (hx ω hC j (mem_filter.mp hj).2)
        have hz : g ω = z := hD
        have hl := hω.1
        have hgω : (g ω : ℝ) = ∑ j ∈ Q (k+1), (Z j ω : ℝ) := by simp [g]
        rw [ps, sum_insert hiP, hs, ← hgω] at hl
        change T < (X i ω : ℝ) + (∑ j ∈ P k, (x j : ℝ)) + (g ω : ℝ) at hl
        rw [hz] at hl
        change a < (X i ω : ℝ)
        dsimp [a]
        linarith
      have eqB : (H k ∩ C) ∩ D = C ∩ (D ∩ EZ) := by
        ext ω
        constructor
        · rintro ⟨⟨hω,hC⟩,hD⟩
          refine ⟨hC,hD,?_⟩
          have hs : ∑ j ∈ P k, (X j ω : ℝ) = ∑ j ∈ P k, (x j : ℝ) :=
            sum_congr rfl fun j hj => congrArg Nat.cast (hx ω hC j (mem_filter.mp hj).2)
          have hz : g ω = z := hD
          have hl := hω.1
          have hgω : (g ω : ℝ) = ∑ j ∈ Q (k+1), (Z j ω : ℝ) := by simp [g]
          rw [qs, sum_insert hiQ, hs, ← hgω] at hl
          change T < (∑ j ∈ P k, (x j : ℝ)) + ((Z i ω : ℝ) + (g ω : ℝ)) at hl
          rw [hz] at hl
          change a < (Z i ω : ℝ)
          dsimp [a]
          linarith
        · rintro ⟨hC,hD,hE⟩
          refine ⟨⟨⟨?_, fun j hj => (hx ω hC j hj).symm ▸ hxcap j hj⟩, hC⟩, hD⟩
          have hs : ∑ j ∈ P k, (X j ω : ℝ) = ∑ j ∈ P k, (x j : ℝ) :=
            sum_congr rfl fun j hj => congrArg Nat.cast (hx ω hC j (mem_filter.mp hj).2)
          have hz : g ω = z := hD
          change T < (∑ j ∈ P k, (X j ω : ℝ)) + ∑ j ∈ Q k, (Z j ω : ℝ)
          have hgω : (g ω : ℝ) = ∑ j ∈ Q (k+1), (Z j ω : ℝ) := by simp [g]
          rw [qs, sum_insert hiQ, hs, ← hgω]
          change T < (∑ j ∈ P k, (x j : ℝ)) + ((Z i ω : ℝ) + (g ω : ℝ))
          rw [hz]
          change a < (Z i ω : ℝ) at hE
          dsimp [a] at hE
          linarith
      have split (S U : Set (Fin n → ℕ)) (hS : MeasurableSet S) (hU : MeasurableSet U) :=
        hXZ.measure_inter_preimage_eq_mul S U hS hU
      let f' (v : Fin n → ℕ) (j : Fin n) := if j < i then v j else 0
      let g' (v : Fin n → ℕ) := ∑ j ∈ Q (k+1), v j
      let C' := f' ⁻¹' {x}
      let D' := g' ⁻¹' {z}
      let E' := {v : Fin n → ℕ | a < (v i : ℝ)}
      have hmC : MeasurableSet C' := (measurable_pi_lambda _ fun j => by
        by_cases hj : j < i
        · simpa [f', hj] using measurable_pi_apply j
        · simp [f', hj, measurable_const]) (measurableSet_singleton _)
      have hmD : MeasurableSet D' := (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        (measurableSet_singleton _)
      have hmE : MeasurableSet E' := MeasurableSet.of_discrete
      have hleft : μ ((C ∩ EX) ∩ D) = μ (C ∩ EX) * μ D :=
        split (C' ∩ E') D' (hmC.inter hmE) hmD
      have hright : μ (C ∩ (D ∩ EZ)) = μ C * (μ D * μ EZ) := by
        calc
          _ = μ C * μ (D ∩ EZ) := split C' (D' ∩ E') hmC (hmD.inter hmE)
          _ = _ := by
            rw [show μ (D ∩ EZ) = μ D * μ EZ from hgf.measure_inter_preimage_eq_mul
              {z} {v : ℕ | a < (v : ℝ)} (measurableSet_singleton _) MeasurableSet.of_discrete]
      have htail : μ (C ∩ EX) ≤ μ C * μ EZ := by
        apply threshold_le μ (X i) (Z i) C a
        intro r
        by_cases hx0 : ∀ j, ¬ j < i → x j = 0
        · have hC : C = {ω | ∀ j, j < i → X j ω = x j} := by
            ext ω
            refine ⟨fun hω j hj => hx ω hω j hj, fun hω => ?_⟩
            change f ω = x
            funext j
            by_cases hj : j < i
            · simp [f, hj, hω j hj]
            · simp [f, hj, hx0 j hj]
          rw [hC, mul_comm]
          simpa only [Set.inter_comm, Set.ofPred_and] using hG1 i x hxcap r
        · push Not at hx0
          obtain ⟨j, hj, hj'⟩ := hx0
          have hC : C = ∅ := by
            refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω => hj' ?_
            have he : f ω = x := hω
            simpa [f, show ¬ j < i by exact not_lt.mpr hj] using (congrFun he j).symm
          simp [hC]
      calc
        _ ≤ μ ((C ∩ EX) ∩ D) := measure_mono sub
        _ = μ (C ∩ EX) * μ D := hleft
        _ ≤ (μ C * μ EZ) * μ D := mul_le_mul_of_nonneg_right htail bot_le
        _ = _ := by rw [eqB, hright]; ac_rfl
    · have hempty : (H (k+1) ∩ C) ∩ D = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro ω ⟨⟨hω,hC⟩,_⟩
        apply hxcap
        intro j hj
        rw [← hx ω hC j hj]
        exact hω.2 j (by omega)
      change μ ((H (k+1) ∩ C) ∩ D) ≤ _
      simp [hempty]
  have descend (k : ℕ) (hk : k ≤ n) : μ (H k) ≤ μ (H 0) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (step k (by omega)).trans (ih (by omega))
  have hp0 : P 0 = ∅ := by ext j; simp [P]
  have hq0 : Q 0 = univ := by ext j; simp [Q]
  have hpn : P n = univ := by ext j; simp [P]
  have hqn : Q n = ∅ := by ext j; simp [Q, not_le.mpr j.isLt]
  simpa [H, hp0, hq0, hpn, hqn, Fin.isLt] using descend n le_rfl
