-- Prove2me | solution 1 for Kyprianou.Ch06.survivingMarkedCountPrefixLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:17:32.337443+00:00
-- url     : https://prove2.me/submissions/761a0ceb-7bb0-4061-bfdb-c3880db6b74a

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Group.Arithmetic
import Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Compare surviving marked prefixes on a common ordered grid, conditional on
the entire count vector. Arbitrary measurable tests of the finite mark vector
follow from equality of weighted rectangles. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (k : Nat) (t : Fin (k+1) → NNReal) (ht : Monotone t)
    (Ns Nf : NNReal → Omega → Nat) (Ys Yf : Nat → Omega → NNReal)
    (K : Omega → WithTop NNReal) (Z : Omega → WithTop Nat)
    (hK : Measurable K) (hZ : Measurable Z)
    (hNs : ∀ u, Measurable (Ns u)) (hNf : ∀ u, Measurable (Nf u))
    (hYs : ∀ n, Measurable (Ys n)) (hYf : ∀ n, Measurable (Yf n))
    (hmono : ∀ᵐ w ∂P, Monotone (fun u => Ns u w) ∧ Monotone (fun u => Nf u w))
    (hmass : ∀ a : Fin (k+1) → Nat,
      P {w | ∀ i, Ns (t i) w = a i} * P {w | (t (Fin.last k) : WithTop NNReal) < K w} =
      P {w | ∀ i, Nf (t i) w = a i} * P {w | (a (Fin.last k) : WithTop Nat) ≤ Z w})
    (hmarks : ∀ (n : Nat) (B : Fin n → Set NNReal), (∀ i, MeasurableSet (B i)) →
      P {w | ∀ i : Fin n, Ys i w ∈ B i} = P {w | ∀ i : Fin n, Yf i w ∈ B i})
    (hs : ∀ (a : Fin (k+1) → Nat) (n : Nat) (B : Fin n → Set NNReal),
      (∀ i, MeasurableSet (B i)) →
      P {w | (∀ j, Ns (t j) w = a j) ∧
        (t (Fin.last k) : WithTop NNReal) < K w ∧ (∀ i : Fin n, Ys i w ∈ B i)} =
      P {w | ∀ j, Ns (t j) w = a j} *
      P {w | (t (Fin.last k) : WithTop NNReal) < K w} *
      P {w | ∀ i : Fin n, Ys i w ∈ B i})
    (hf : ∀ (a : Fin (k+1) → Nat) (z : WithTop Nat) (n : Nat) (B : Fin n → Set NNReal),
      (∀ i, MeasurableSet (B i)) →
      P {w | (∀ j, Nf (t j) w = a j) ∧ Z w = z ∧ (∀ i : Fin n, Yf i w ∈ B i)} =
      P {w | ∀ j, Nf (t j) w = a j} *
      P {w | Z w = z} *
      P {w | ∀ i : Fin n, Yf i w ∈ B i})
    (m : Nat) (j : Fin m → Fin (k+1)) (B : Fin m → Set NNReal)
    (hB : ∀ i, MeasurableSet (B i)) :
    P {w | (t (Fin.last k) : WithTop NNReal) < K w ∧
      ∀ i : Fin m, (∑ l ∈ Finset.range (Ns (t (j i)) w), Ys l w) ∈ B i} =
    P {w | (Nf (t (Fin.last k)) w : WithTop Nat) ≤ Z w ∧
      ∀ i : Fin m, (∑ l ∈ Finset.range (Nf (t (j i)) w), Yf l w) ∈ B i} := by
  classical
  let C := Fin (k+1) → Nat
  let As (a : C) : Set Omega := {w | (∀ i, Ns (t i) w = a i) ∧
    (t (Fin.last k) : WithTop NNReal) < K w}
  let Af (a : C) : Set Omega := {w | (∀ i, Nf (t i) w = a i) ∧
    (a (Fin.last k) : WithTop Nat) ≤ Z w}
  have countMeas (N : NNReal → Omega → Nat) (hN : ∀ u, Measurable (N u)) (a : C) :
      MeasurableSet {w | ∀ i, N (t i) w = a i} := by
    have h : {w | ∀ i, N (t i) w = a i} = ⋂ i, {w | N (t i) w = a i} := by ext w; simp
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hN _) measurable_const
  have hAs (a : C) : MeasurableSet (As a) :=
    (countMeas Ns hNs a).inter (measurableSet_lt measurable_const hK)
  have hAf (a : C) : MeasurableSet (Af a) :=
    (countMeas Nf hNf a).inter (measurableSet_le measurable_const hZ)
  let n (a : C) : Nat := ∑ i : Fin (k+1), a i
  have hn (a : C) (i : Fin (k+1)) : a i ≤ n a :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)
  let V (a : C) (Y : Nat → Omega → NNReal) (w : Omega) : Fin (n a) → NNReal :=
    fun i => Y i w
  have hV (a : C) (Y : Nat → Omega → NNReal) (hY : ∀ l, Measurable (Y l)) :
      Measurable (V a Y) := measurable_pi_lambda _ fun i => hY i
  let Test (a : C) : Set (Fin (n a) → NNReal) :=
    {v | ∀ i : Fin m, (∑ l : Fin (n a), if (l : Nat) < a (j i) then v l else 0) ∈ B i}
  have hTest (a : C) : MeasurableSet (Test a) := by
    have he : Test a = ⋂ i : Fin m, (fun v : Fin (n a) → NNReal =>
      ∑ l : Fin (n a), if (l : Nat) < a (j i) then v l else 0) ⁻¹' B i := by
      ext v; simp [Test]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.preimage (hB i)
    apply Finset.measurable_sum
    intro l _
    split
    · exact measurable_pi_apply l
    · exact measurable_const
  have hsum (a : C) (Y : Nat → Omega → NNReal) (w : Omega) (i : Fin m) :
      (∑ l : Fin (n a), if (l : Nat) < a (j i) then V a Y w l else 0) =
        ∑ l ∈ Finset.range (a (j i)), Y l w := by
    simp only [V]
    change (∑ l : Fin (n a), (fun l : Nat => if l < a (j i) then Y l w else 0) l) = _
    rw [Fin.sum_univ_eq_sum_range (fun l : Nat => if l < a (j i) then Y l w else 0) (n a)]
    rw [← Finset.sum_filter]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hn a (j i)),h⟩⟩
  let Es (a : C) := As a ∩ (V a Ys) ⁻¹' Test a
  let Ef (a : C) := Af a ∩ (V a Yf) ⁻¹' Test a
  have hEq (a : C) : P (Es a) = P (Ef a) := by
    -- Weighted rectangle comparison: use the same mark law and the count
    -- mass identity, extending fast-count atoms to the full survival tail.
    let mu := Measure.map (V a Ys) (P.restrict (As a))
    let nu := Measure.map (V a Yf) (P.restrict (Af a))
    have hrect (U : Fin (n a) → Set NNReal) (hU : ∀ i, MeasurableSet (U i)) :
        P (As a ∩ {w | ∀ i : Fin (n a), Ys i w ∈ U i}) =
        P (Af a ∩ {w | ∀ i : Fin (n a), Yf i w ∈ U i}) := by
      let D : Set Omega := {w | (∀ j, Nf (t j) w = a j) ∧
        ∀ i : Fin (n a), Yf i w ∈ U i}
      have hD : MeasurableSet D := by
        have he : D = {w | ∀ j, Nf (t j) w = a j} ∩
            ⋂ i : Fin (n a), (Yf i) ⁻¹' U i := by ext w; simp [D]
        rw [he]
        exact (countMeas Nf hNf a).inter (MeasurableSet.iInter fun i => hYf i (hU i))
      have hfac (z : WithTop Nat) : P (D ∩ Z ⁻¹' {z}) =
          (P {w | ∀ j, Nf (t j) w = a j} *
          P {w | ∀ i : Fin (n a), Yf i w ∈ U i}) * P (Z ⁻¹' {z}) := by
        have he : D ∩ Z ⁻¹' {z} =
            {w | (∀ j, Nf (t j) w = a j) ∧ Z w = z ∧
              (∀ i : Fin (n a), Yf i w ∈ U i)} := by
          ext w; simp [D, and_left_comm, and_comm]
        rw [he, hf a z (n a) U hU]
        simp [Set.preimage, mul_assoc, mul_comm]
      have htail := Kyprianou.Ch06.geometricCountTailRectangleFactorisation
        P Z hZ D hD _ hfac (a (Fin.last k))
      have heS : As a ∩ {w | ∀ i : Fin (n a), Ys i w ∈ U i} =
        {w | (∀ j, Ns (t j) w = a j) ∧ (t (Fin.last k) : WithTop NNReal) < K w ∧
          (∀ i : Fin (n a), Ys i w ∈ U i)} := by ext w; simp [As,and_assoc]
      have heF : Af a ∩ {w | ∀ i : Fin (n a), Yf i w ∈ U i} =
        D ∩ {w | (a (Fin.last k) : WithTop Nat) ≤ Z w} := by
          ext w; simp [Af,D,and_assoc,and_comm]
      rw [heS, heF, hs a (n a) U hU, htail, hmass a, hmarks (n a) U hU]
      ac_rfl
    have heq : mu = nu := by
      apply ext_of_generate_finite
        (Set.pi univ '' Set.pi univ (fun _ : Fin (n a) => {s : Set NNReal | MeasurableSet s}))
        generateFrom_pi.symm isPiSystem_pi
      · rintro _ ⟨U, hU, rfl⟩
        have hu (i : Fin (n a)) : MeasurableSet (U i) := hU i (mem_univ i)
        have hm : MeasurableSet (Set.pi univ U) := MeasurableSet.pi (to_countable univ) fun i _ => hu i
        change Measure.map (V a Ys) (P.restrict (As a)) (Set.pi univ U) =
          Measure.map (V a Yf) (P.restrict (Af a)) (Set.pi univ U)
        rw [Measure.map_apply (hV a Ys hYs) hm, Measure.map_apply (hV a Yf hYf) hm,
          Measure.restrict_apply (hV a Ys hYs hm), Measure.restrict_apply (hV a Yf hYf hm)]
        simpa [Set.inter_comm, Set.preimage, Set.mem_univ_pi,V] using hrect U hu
      · have hh := hrect (fun _ => univ) (fun _ => MeasurableSet.univ)
        change Measure.map (V a Ys) (P.restrict (As a)) univ =
          Measure.map (V a Yf) (P.restrict (Af a)) univ
        rw [Measure.map_apply (hV a Ys hYs) MeasurableSet.univ,
          Measure.map_apply (hV a Yf hYf) MeasurableSet.univ]
        simpa using hh
    have hh := congrArg (fun M : Measure (Fin (n a) → NNReal) => M (Test a)) heq
    change Measure.map (V a Ys) (P.restrict (As a)) (Test a) =
      Measure.map (V a Yf) (P.restrict (Af a)) (Test a) at hh
    rw [Measure.map_apply (hV a Ys hYs) (hTest a), Measure.map_apply (hV a Yf hYf) (hTest a),
      Measure.restrict_apply (hV a Ys hYs (hTest a)), Measure.restrict_apply (hV a Yf hYf (hTest a))] at hh
    simpa [Es,Ef,Set.inter_comm] using hh
  have hEs (a : C) : MeasurableSet (Es a) := (hAs a).inter (hV a Ys hYs (hTest a))
  have hEf (a : C) : MeasurableSet (Ef a) := (hAf a).inter (hV a Yf hYf (hTest a))
  have hdS : Pairwise (Disjoint on Es) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro w ha hb
    exact hab (funext fun i => ((ha.1.1 i).symm.trans (hb.1.1 i)))
  have hdF : Pairwise (Disjoint on Ef) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro w ha hb
    exact hab (funext fun i => ((ha.1.1 i).symm.trans (hb.1.1 i)))
  have huS : (⋃ a, Es a) = {w | (t (Fin.last k) : WithTop NNReal) < K w ∧
      ∀ i : Fin m, (∑ l ∈ Finset.range (Ns (t (j i)) w), Ys l w) ∈ B i} := by
    ext w
    simp only [mem_iUnion,Es,As,mem_inter_iff,mem_ofPred_eq,mem_preimage,Test]
    constructor
    · rintro ⟨a,⟨hc,hk⟩,hm⟩
      refine ⟨hk,fun i => ?_⟩
      rw [hc (j i), ← hsum a Ys w i]
      exact hm i
    · rintro ⟨hk,hm⟩
      refine ⟨fun i => Ns (t i) w,⟨fun _ => rfl,hk⟩,fun i => ?_⟩
      rw [hsum]
      exact hm i
  have huF : (⋃ a, Ef a) = {w | (Nf (t (Fin.last k)) w : WithTop Nat) ≤ Z w ∧
      ∀ i : Fin m, (∑ l ∈ Finset.range (Nf (t (j i)) w), Yf l w) ∈ B i} := by
    ext w
    simp only [mem_iUnion,Ef,Af,mem_inter_iff,mem_ofPred_eq,mem_preimage,Test]
    constructor
    · rintro ⟨a,⟨hc,hk⟩,hm⟩
      rw [hc (Fin.last k)]
      refine ⟨hk,fun i => ?_⟩
      rw [hc (j i), ← hsum a Yf w i]
      exact hm i
    · rintro ⟨hk,hm⟩
      refine ⟨fun i => Nf (t i) w,⟨fun _ => rfl,hk⟩,fun i => ?_⟩
      rw [hsum]
      exact hm i
  rw [← huS, ← huF, measure_iUnion hdS hEs, measure_iUnion hdF hEf]
  exact tsum_congr hEq
