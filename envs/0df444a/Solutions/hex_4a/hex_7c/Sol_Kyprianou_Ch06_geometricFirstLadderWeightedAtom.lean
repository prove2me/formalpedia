-- Prove2me | solution 1 for Kyprianou.Ch06.geometricFirstLadderWeightedAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:29:43.116936+00:00
-- url     : https://prove2.me/submissions/1fa99fe2-b8c9-43b1-9f8b-4f511f6531a7

import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Factor a measurable finite increment-vector event against the
survival tail of the independent geometric clock. -/
private theorem localTail {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0<p ∧ p<1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (k n : Nat) (B : Set (Fin k → Real)) (hB : MeasurableSet B) :
    P {w | n ≤ Gamma w ∧ (fun i : Fin k => S (i.val+1) w-S i.val w) ∈ B} =
      ENNReal.ofReal ((1-p)^n) *
      P {w | (fun i : Fin k => S (i.val+1) w-S i.val w) ∈ B} := by
  let I (i : Nat) (w : Omega) := S (i+1) w-S i w
  have hI (i : Nat) : Measurable (I i) := (hS _).sub (hS _)
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  let V (w : Omega) := fun i : Fin k => I i.val w
  let A := V ⁻¹' B
  have hA : MeasurableSet A := (measurable_pi_lambda _ fun i => hI _ ) hB
  have hbase := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu univ k 0
    (fun C hC => by
      simp only [univ_inter,measure_univ,one_mul]
      have hm (i : Fin (k+0)) : mu (C i) = P {w | S 1 w ∈ C i} :=
        Measure.map_apply (hS 1) (hC i)
      simp_rw [hm]
      exact hRect _ C hC)
    B univ hB MeasurableSet.univ
  simp only [univ_inter,mem_univ,true_and,and_true,measure_univ,one_mul,mul_one] at hbase
  have hbase' : P A = (Measure.pi fun _ : Fin k => mu) B := hbase
  let Z (w : Omega) : WithTop Nat := Gamma w
  have hZ : Measurable Z := (measurable_of_countable _).comp hGamma
  have hmass (i : Nat) : P {w | Z w = (i : WithTop Nat)} =
      ENNReal.ofReal ((1-(1-p))*(1-p)^i) := by
    rw [show {w | Z w=(i:WithTop Nat)} = {w | Gamma w=i} by
      ext w; change (Gamma w : WithTop Nat) = (i:WithTop Nat) ↔ Gamma w=i
      exact WithTop.coe_inj]
    rw [hGeo]; congr 1; ring
  have htail := Kyprianou.Ch06.geometricCountSurvivalWithInfinity P Z hZ (1-p)
    ⟨sub_pos.mpr hp.2,by linarith [hp.1]⟩ hmass n
  have hAtoms (z : WithTop Nat) : P (A ∩ Z ⁻¹' {z}) = P A * P (Z ⁻¹' {z}) := by
    cases z with
    | top =>
      have he : Z ⁻¹' {⊤} = ∅ := by
        ext w
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
        exact WithTop.coe_ne_top
      simp [he]
    | coe m =>
      have hZatom : Z ⁻¹' {(m : WithTop Nat)} = {w | Gamma w=m} := by
        ext w
        change (Gamma w : WithTop Nat) = (m:WithTop Nat) ↔ Gamma w=m
        exact WithTop.coe_inj
      change P (A ∩ Z ⁻¹' {(m : WithTop Nat)}) = P A * P (Z ⁻¹' {(m : WithTop Nat)})
      rw [hZatom,Set.inter_comm A]
      have hblock := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu {w | Gamma w=m} k 0
        (fun C hC => by
          have hh := hGeoIndependent m (k+0) C hC
          rw [hRect _ C hC] at hh
          have hm (i : Fin (k+0)) : mu (C i) = P {w | S 1 w ∈ C i} :=
            Measure.map_apply (hS 1) (hC i)
          simp_rw [hm]
          exact hh)
        B univ hB MeasurableSet.univ
      simp only [mem_univ,and_true,mul_one,measure_univ] at hblock
      change P ({w | Gamma w=m} ∩ A) =
        P {w | Gamma w=m} * (Measure.pi fun _ : Fin k => mu) B at hblock
      rw [hblock,← hbase',mul_comm]
  have hh := Kyprianou.Ch06.geometricCountTailRectangleFactorisation P Z hZ A hA (P A) hAtoms n
  rw [htail,mul_comm] at hh
  have he : {w | (n : WithTop Nat) ≤ Z w} = {w | n ≤ Gamma w} := by
    ext w
    change (n : WithTop Nat) ≤ (Gamma w : WithTop Nat) ↔ _
    exact WithTop.coe_le_coe
  rw [he,Set.inter_comm] at hh
  exact hh


/-- The successful first ladder time-position measure on each epoch is
weighted by geometric survival, including arbitrary measurable mark tests. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat) (N : Omega → WithTop Nat)
    (p : Real) (hp : 0<p ∧ p<1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hNdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (k : Nat) (A : Set (Nat × Real)) (hA : MeasurableSet A) :
    P {w | k ≤ Gamma w ∧ N w=(k:WithTop Nat) ∧ (k,S k w)∈A} =
      ENNReal.ofReal ((1-p)^k)*P {w | N w=(k:WithTop Nat) ∧ (k,S k w)∈A} := by
  classical
  let F (v : Fin k → Real) (j : Nat) : Real :=
    ∑ i ∈ Finset.range j, if h : i<k then v ⟨i,h⟩ else 0
  have hF (j : Nat) : Measurable (fun v => F v j) := by
    apply Finset.measurable_sum
    intro i hi
    by_cases h : i<k
    · simpa [h] using (measurable_pi_apply (⟨i,h⟩ : Fin k))
    · simp [h]
  let V (w : Omega) (i : Fin k) := S (i.val+1) w-S i.val w
  have htel (j : Nat) (hj : j≤k) (w : Omega) (hw : S 0 w=0) : F (V w) j = S j w := by
    change (∑ i ∈ Finset.range j, if h : i<k then S (i+1) w-S i w else 0) = _
    have he : (∑ i ∈ Finset.range j, if h : i<k then S (i+1) w-S i w else 0) =
      ∑ i ∈ Finset.range j, (S (i+1) w-S i w) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    rw [he]
    simpa only [hw,sub_zero] using Finset.sum_range_sub (fun i => S i w) j
  let B : Set (Fin k → Real) := {v | 0<k ∧ 0<F v k ∧
      (∀ i : Nat, 0 < i → i < k → F v i ≤ 0) ∧ (k,F v k)∈A}
  have hB : MeasurableSet B := by
    apply (MeasurableSet.const _).inter
    apply (measurableSet_lt measurable_const (hF k)).inter
    apply MeasurableSet.inter _ ((measurable_const.prodMk (hF k)) hA)
    change MeasurableSet {v : Fin k → Real | ∀ i : Nat, 0 < i → i < k → F v i ≤ 0}
    rw [show {v : Fin k → Real | ∀ i : Nat, 0 < i → i < k → F v i ≤ 0} =
      ⋂ i : Nat, {v | 0 < i → i < k → F v i ≤ 0} by ext v; simp]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : 0 < i ∧ i < k
    · simpa [hi.1,hi.2] using measurableSet_le (hF i) measurable_const
    · rcases not_and_or.mp hi with h|h <;> simp [h]
  have hsame : ({w | V w∈B} : Set Omega) =ᵐ[P]
      {w | N w=(k:WithTop Nat) ∧ (k,S k w)∈A} := by
    filter_upwards [hZero] with w hw
    apply propext
    have hcrit := (Kyprianou.Ch06.firstStrictLadderEpochCriterion (fun i => S i w)).1 k
    change (0<k ∧ 0<F (V w) k ∧ (∀ i : Nat, 0 < i → i < k → F (V w) i ≤ 0) ∧
      (k,F (V w) k)∈A) ↔ (N w=(k:WithTop Nat) ∧ (k,S k w)∈A)
    rw [hNdef,hcrit,htel k le_rfl w hw]
    constructor
    · rintro ⟨hk,hs,hprev,ha⟩
      exact ⟨⟨hk,hs,fun i hi hik => by simpa only [htel i hik.le w hw] using hprev i hi hik⟩,ha⟩
    · rintro ⟨⟨hk,hs,hprev⟩,ha⟩
      exact ⟨hk,hs,fun i hi hik => by simpa only [htel i hik.le w hw] using hprev i hi hik,ha⟩
  have hsame' : ({w | k≤Gamma w ∧ V w∈B} : Set Omega) =ᵐ[P]
      {w | k≤Gamma w ∧ N w=(k:WithTop Nat) ∧ (k,S k w)∈A} := by
    filter_upwards [hsame] with w hw
    apply propext
    change (k≤Gamma w ∧ V w∈B) ↔ _
    have he : V w ∈ B ↔ (N w=(k:WithTop Nat) ∧ (k,S k w)∈A) := Iff.of_eq hw
    exact and_congr_right fun _ => he
  have h := localTail P S Gamma p hp hS hGamma hRect hGeo hGeoIndependent k k B hB
  rw [measure_congr hsame',measure_congr hsame] at h
  exact h
