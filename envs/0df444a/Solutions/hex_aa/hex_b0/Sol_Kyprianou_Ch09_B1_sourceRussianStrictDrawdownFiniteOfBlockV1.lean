-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianStrictDrawdownFiniteOfBlockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:42.751923+00:00
-- url     : https://prove2.me/submissions/ea32c39b-99d5-4123-a100-14bb014b8198

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Independent blocks with a positive probability of an increment below
−z force the source strict drawdown clock above z to be finite almost surely. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x z : ℝ) (Δ : ℝ≥0)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hΔ : 0 < Δ) (hNeg : P {w | X Δ w < -z} ≠ 0) :
    ∀ᵐ w ∂P, firstStrictReflectedAbove X x z w ≠ ⊤ := by
  rcases hBV with ⟨hd, _, _, hSplit, hMonoS, _⟩
  have hXm (t : ℝ≥0) : Measurable (X t) := by
    suffices h : Measurable[F t] (X t) from h.mono (F.le t) le_rfl
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
  let t : ℕ → ℝ≥0 := fun n => (n : ℝ≥0) * Δ
  let A : ℕ → Ω → ℝ := fun n w => X (t (n+1)) w - X (t n) w
  let B : ℕ → Set Ω := fun n => A n ⁻¹' Iio (-z)
  have hStep (n : ℕ) : t (n+1) = t n + Δ := by
    simp [t, Nat.cast_succ, add_mul]
  have hTm : Monotone t := by
    intro a b hab
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) bot_le
  have hAm (n : ℕ) : Measurable (A n) := (hXm (t (n+1))).sub (hXm (t n))
  have hBm (n : ℕ) : MeasurableSet (B n) := hAm n measurableSet_Iio
  have hAi : iIndepFun A P := hX.1.indep_increments.nat hTm
  have hBi : iIndepSet B P := by
    have hi : iIndep (fun n => MeasurableSpace.comap (A n) inferInstance) P := hAi
    refine iIndepSets.iIndepSet_of_mem
      (π := fun n => {C : Set Ω | @MeasurableSet Ω (MeasurableSpace.comap (A n) inferInstance) C})
      ?_ hBm hi.iIndepSets'
    intro n
    exact ⟨Iio (-z), measurableSet_Iio, rfl⟩
  have hMass (n : ℕ) : P (B n) = P {w | X Δ w < -z} := by
    have hID := hX.1.stationary_increments (t n) Δ
    have h0 : LevyFoundations.increment X 0 Δ = X Δ := by
      funext w
      simp [LevyFoundations.increment, hX.1.start_zero]
    rw [h0, ← hStep n] at hID
    exact hID.measure_mem_eq measurableSet_Iio
  have hSum : (∑' n, P (B n)) = ⊤ := by
    simp_rw [hMass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hNeg
  have hOne := measure_limsup_eq_one hBm hBi hSum
  have hAe : ∀ᵐ w ∂P, w ∈ ⋃ n, B n := by
    apply (ae_mem_iff_measure_eq (MeasurableSet.iUnion hBm).nullMeasurableSet).2
    apply le_antisymm (measure_mono (subset_univ _))
    rw [measure_univ, ← hOne]
    exact measure_mono (limsup_le_iSup (f := atTop) (u := B))
  filter_upwards [hAe, hSplit, hMonoS] with w hw hSp hS
  obtain ⟨n, hn⟩ := mem_iUnion.mp hw
  have hIncr : X (t (n+1)) w - X (t n) w < -z := hn
  have hTime0 : 0 < t (n+1) := mul_pos (by exact_mod_cast Nat.succ_pos n) hΔ
  have hTimele : t n ≤ t (n+1) := hTm (Nat.le_succ n)
  have hBdd : BddAbove ((fun k : ℝ≥0 => X k w) '' Icc 0 (t (n+1))) := by
    refine ⟨d * (t (n+1) : ℝ), ?_⟩
    rintro y ⟨k, hk, rfl⟩
    have hs : 0 ≤ S k w := by simpa [hS.1] using hS.2 0 k bot_le
    change X k w ≤ d * (t (n+1) : ℝ)
    rw [hSp k]
    exact (sub_le_self _ hs).trans
      (mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ t (n+1) from by exact_mod_cast hk.2) hd.le)
  have hSup : X (t n) w ≤ sSup ((fun k : ℝ≥0 => X k w) '' Icc 0 (t (n+1))) :=
    le_csSup hBdd ⟨t n, ⟨bot_le, hTimele⟩, rfl⟩
  have hStrict : z < max x (sSup ((fun k : ℝ≥0 => X k w) '' Icc 0 (t (n+1)))) -
      X (t (n+1)) w := by
    have hh := hSup.trans (le_max_right x _)
    linarith
  unfold firstStrictReflectedAbove
  have h : sInf {u : WithTop ℝ≥0 | ∃ k : ℝ≥0, 0 < k ∧
      z < max x (sSup ((fun l : ℝ≥0 => X l w) '' Icc 0 k)) - X k w ∧ u = ↑k}
      ≤ (↑(t (n+1)) : WithTop ℝ≥0) :=
    csInf_le ⟨⊥, by intro a _; exact bot_le⟩ ⟨t (n+1), hTime0, hStrict, rfl⟩
  exact ne_of_lt (h.trans_lt (WithTop.coe_lt_top _))
