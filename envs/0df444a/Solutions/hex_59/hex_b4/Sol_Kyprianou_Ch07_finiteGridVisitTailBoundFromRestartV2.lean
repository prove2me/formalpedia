-- Prove2me | solution 1 for Kyprianou.Ch07.finiteGridVisitTailBoundFromRestartV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:32:12.27663+00:00
-- url     : https://prove2.me/submissions/e7938f71-e808-4b6b-a136-89f42b620b9d

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem successfulShortStayGivesTailOccupationV2
    (f : NNReal → ℝ) (T s δ : NNReal) (hs : T ≤ s)
    (a b : ℝ) (hcenter : |f s| < a)
    (hstay : ∀ u < δ, |f (s + u) - f s| ≤ b - a) :
    (δ : ENNReal) ≤ ∫⁻ t : ℝ in Ici (T : ℝ),
      if |f t.toNNReal| < b then 1 else 0 := by
  let J : Set ℝ := Ico (s : ℝ) ((s : ℝ) + (δ : ℝ))
  have hm : MeasurableSet J := measurableSet_Ico
  have hsub : J ⊆ Ici (T : ℝ) := fun t ht => (show (T : ℝ) ≤ (s : ℝ) from hs).trans ht.1
  calc
    (δ : ENNReal) = ∫⁻ t : ℝ in Ici (T : ℝ), J.indicator 1 t := by
      rw [lintegral_indicator_one hm, Measure.restrict_apply hm, inter_eq_left.mpr hsub]
      change (δ : ENNReal) = volume (Ico (s : ℝ) ((s : ℝ) + (δ : ℝ)))
      rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ J
      · have hts : 0 ≤ t - (s : ℝ) := sub_nonneg.mpr ht.1
        have ht0 : 0 ≤ t := (NNReal.coe_nonneg s).trans ht.1
        let u : NNReal := (t - (s : ℝ)).toNNReal
        have huu : (u : ℝ) = t - (s : ℝ) := Real.coe_toNNReal _ hts
        have hu : u < δ := by
          apply NNReal.coe_lt_coe.mp
          rw [huu]
          have := ht.2
          linarith
        have he : s + u = t.toNNReal := by
          apply NNReal.coe_injective
          rw [NNReal.coe_add, huu, Real.coe_toNNReal _ ht0]
          ring
        have hb : |f t.toNNReal| < b := by
          rw [← he]
          calc
            |f (s + u)| = |f (s + u) - f s + f s| := by ring_nf
            _ ≤ |f (s + u) - f s| + |f s| := abs_add_le _ _
            _ < b := by linarith [hstay u hu]
        simp [ht, hb]
      · simp [ht]



private theorem finiteFirstOccurrenceDisjointCoverV2
    {Ω : Type} [MeasurableSpace Ω]
    (n : ℕ) (H : Fin n → Set Ω) (hH : ∀ i, MeasurableSet (H i)) :
    let A (i : Fin n) := {w | w ∈ H i ∧ ∀ j < i, w ∉ H j}
    (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = ⋃ i, H i := by
  classical
  let A (i : Fin n) := {w | w ∈ H i ∧ ∀ j < i, w ∉ H j}
  change (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = ⋃ i, H i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have he : A i = H i ∩ ⋂ j : {j : Fin n // j < i}, (H j.val)ᶜ := by
      ext w
      simp [A]
    rw [he]
    exact (hH i).inter (MeasurableSet.iInter fun j => (hH j.val).compl)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  · ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.1⟩
    · rintro ⟨i, hi⟩
      let p (k : ℕ) := ∃ hk : k < n, w ∈ H ⟨k, hk⟩
      have hp : ∃ k, p k := ⟨i.val, i.isLt, hi⟩
      obtain ⟨hk, hw⟩ := Nat.find_spec hp
      refine ⟨⟨Nat.find hp,hk⟩, hw, ?_⟩
      intro j hj hmem
      exact (Nat.not_lt_of_ge (Nat.find_min' hp (show p j.val from ⟨j.isLt,hmem⟩))) hj




theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (hX : ∀ t, @Measurable Ω ℝ (F t) _ (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s + u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (T δ : NNReal) (a b : ℝ) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C)
    (hCstay : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      f ∈ C → ∀ u < δ, |f u| ≤ b - a)
    (n : ℕ) (s : Fin n → NNReal) (hs : StrictMono s) (hTs : ∀ i, T ≤ s i) :
    P {w | (fun u => X u w) ∈ C} * P {w | ∃ i : Fin n, |X (s i) w| < a} ≤
      P {w | (δ : ENNReal) ≤ ∫⁻ t : ℝ in Ici (T : ℝ),
        if |X t.toNNReal w| < b then 1 else 0} := by
  classical
  let H (i : Fin n) : Set Ω := {w | |X (s i) w| < a}
  have hF (t : NNReal) : Measurable (X t) := (hX t).mono (F.le t) le_rfl
  have hHt (i j : Fin n) (hj : j ≤ i) : MeasurableSet[F (s i)] (H j) := by
    have he : H j = (X (s j)) ⁻¹' Ioo (-a) a := by
      ext w
      change |X (s j) w| < a ↔ -a < X (s j) w ∧ X (s j) w < a
      exact abs_lt
    rw [he]
    exact F.mono (hs.monotone hj) _ ((hX (s j)) measurableSet_Ioo)
  have hH i : MeasurableSet (H i) := F.le _ _ (hHt i i le_rfl)
  let A (i : Fin n) : Set Ω := {w | w ∈ H i ∧ ∀ j < i, w ∉ H j}
  obtain ⟨hA, hdis, hU⟩ := finiteFirstOccurrenceDisjointCoverV2 n H hH
  have hAf (i : Fin n) : MeasurableSet[F (s i)] (A i) := by
    have he : A i = H i ∩ ⋂ j : {j : Fin n // j < i}, (H j.val)ᶜ := by
      ext w
      simp [A]
    rw [he]
    exact (hHt i i le_rfl).inter (MeasurableSet.iInter fun j =>
      (hHt i j.val j.property.le).compl)
  let Y (i : Fin n) (w : Ω) (u : NNReal) := X (s i + u) w - X (s i) w
  have hY (i : Fin n) : Measurable (Y i) :=
    measurable_pi_lambda _ (fun u => (hF (s i + u)).sub (hF (s i)))
  let B (i : Fin n) : Set Ω := (Y i) ⁻¹' C
  have hB (i : Fin n) : MeasurableSet (B i) := hY i hC
  let p := P {w | (fun u => X u w) ∈ C}
  have hcond (i : Fin n) : P (A i ∩ B i) = p * P (A i) := by
    have hh := congrArg (fun μ : Measure (NNReal → ℝ) => μ C) (hDet (s i) (A i) (hAf i))
    have hpath : Measurable (fun w u => X u w) := measurable_pi_lambda _ hF
    rw [Measure.map_apply (hY i) hC,
      Measure.restrict_apply (hB i), Measure.smul_apply, Measure.map_apply hpath hC] at hh
    change P (B i ∩ A i) = P (A i) • p at hh
    simpa only [inter_comm, smul_eq_mul, mul_comm] using hh
  have hh : Pairwise fun i j => Disjoint (A i ∩ B i) (A j ∩ B j) :=
    fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left
  have heq : {w : Ω | ∃ i : Fin n, |X (s i) w| < a} = ⋃ i, H i := by
    ext w
    simp [H]
  rw [heq, ← hU, measure_iUnion hdis hA, ← ENNReal.tsum_mul_left]
  have he : (∑' i, p * P (A i)) = P (⋃ i, A i ∩ B i) := by
    rw [measure_iUnion hh (fun i => (hA i).inter (hB i))]
    simp only [hcond]
  change (∑' i, p * P (A i)) ≤ _
  rw [he]
  apply measure_mono_ae
  filter_upwards [hRC] with w hrc hw
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
  have hYrc : ∀ t, ContinuousWithinAt (Y i w) (Ici t) t := by
    intro t
    have hadd : ContinuousWithinAt (fun u : NNReal => s i + u) (Ici t) t :=
      (continuous_const.add continuous_id).continuousWithinAt
    have hm : MapsTo (fun u : NNReal => s i + u) (Ici t) (Ici (s i + t)) :=
      fun u hu => by
        change s i + t ≤ s i + u
        exact add_le_add_right (show t ≤ u from hu) _
    exact ((hrc (s i + t)).comp hadd hm).sub continuousWithinAt_const
  exact successfulShortStayGivesTailOccupationV2 (fun u => X u w) T (s i) δ (hTs i)
    a b hi.1.1 (hCstay (Y i w) hYrc hi.2)

