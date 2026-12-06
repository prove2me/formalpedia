-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianStrictDrawdownAdmissibleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:26.343231+00:00
-- url     : https://prove2.me/submissions/808a80ac-997b-4906-9363-905f33c66924

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_e8.hex_94.Thm_Kyprianou_Ch08_StageB_infimumReflectedUpperStoppingTimeWithPastNullSetsV1
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Chapter 9's strict drawdown clock is an actual stopping time. We
apply the Chapter 8 strict reflected clock to the sign-reversed path,
using the completed right-continuous source filtration. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x z : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J) (hz : 0 < z) :
    AdmissibleStop F (firstStrictReflectedAbove X x z) := by
  rcases hBV with ⟨hd, _, _, hSplit, hS, _⟩
  let V : ℝ≥0 → Ω → ℝ := fun t w => -X t w
  letI : F.IsRightContinuous := ⟨by
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hX.2.2 t]
    exact le_rfl⟩
  have hPast (s t : ℝ≥0) (hst : s ≤ t) : Measurable[F t] (V s) := by
    suffices h : Measurable[F t] (X s) from h.neg
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)
  have hNull (t : ℝ≥0) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    rw [hX.2.1 t]
    let N := toMeasurable P A
    have hNm : @MeasurableSet Ω mΩ N := measurableSet_toMeasurable P A
    have hN0 : P N = 0 := (measure_toMeasurable (μ := P) A).trans hA
    have hNA : A ⊆ N := subset_toMeasurable P A
    let mN := MeasurableSpace.generateFrom {C : Set Ω |
      ∃ N : Set Ω, @MeasurableSet Ω mΩ N ∧ P N = 0 ∧ C ⊆ N}
    have hm : @MeasurableSet Ω mN A := MeasurableSpace.measurableSet_generateFrom
      ⟨N, hNm, hN0, hNA⟩
    exact (show mN ≤ PerfCorrMSQ.natFiltr X t ⊔ mN from le_sup_right) A hm
  have hPath : ∀ᵐ w ∂P, (∀ t, ContinuousWithinAt (fun s => V s w) (Ici t) t) ∧
      (∀ t, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = V s w}) := by
    filter_upwards [hX.1.cadlag_ae, hSplit, hS] with w hw hSp hs
    refine ⟨fun t => (hw t).1.neg, ?_⟩
    intro t
    refine ⟨-d * (t : ℝ), ?_⟩
    rintro y ⟨s, hst, rfl⟩
    have hS0 : 0 ≤ S s w := by simpa [hs.1] using hs.2 0 s bot_le
    have hm := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from by exact_mod_cast hst) hd.le
    change -d * (t : ℝ) ≤ -X s w
    rw [hSp s]
    linarith
  have hDual (t : ℝ≥0) (w : Ω) : reflectAtInf V x t w =
      max x (sSup ((fun s : ℝ≥0 => X s w) '' Icc 0 t)) - X t w := by
    unfold reflectAtInf runningInf
    let A : Set ℝ := (fun s : ℝ≥0 => X s w) '' Icc 0 t
    have hN : {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = V s w} = -A := by
      ext y
      change (∃ s : ℝ≥0, s ≤ t ∧ y = -X s w) ↔ ∃ s : ℝ≥0, s ∈ Icc 0 t ∧ X s w = -y
      constructor
      · rintro ⟨s,hs,hE⟩
        exact ⟨s,⟨bot_le,hs⟩,by linarith⟩
      · rintro ⟨s,hs,hE⟩
        exact ⟨s,hs.2,by linarith⟩
    change -X t w - min (sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = V s w}) (-x) =
      max x (sSup A) - X t w
    rw [hN, Real.sInf_neg, min_neg_neg, max_comm]
    ring
  have hEq : reflectedInfExit V x z = firstStrictReflectedAbove X x z := by
    funext w
    unfold reflectedInfExit tauPlus firstStrictReflectedAbove
    simp_rw [hDual]
    congr 1
    ext a
    constructor
    · rintro ⟨s, h1, h2, h3⟩
      exact ⟨s, h1, h3, h2.symm⟩
    · rintro ⟨s, h1, h2, h3⟩
      exact ⟨s, h1, h3.symm, h2⟩
  have hStop := infimumReflectedUpperStoppingTimeWithPastNullSetsV1 P F V x z hz hPast hNull hPath
  rw [hEq] at hStop
  exact hStop
