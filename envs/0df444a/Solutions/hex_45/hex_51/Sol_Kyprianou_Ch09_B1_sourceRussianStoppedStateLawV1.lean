-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianStoppedStateLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:25:33.180627+00:00
-- url     : https://prove2.me/submissions/51e84fb4-1c2a-43e7-a50a-d77991fcd507

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_de.hex_55.Thm_Kyprianou_Ch09_B1_sourceBoundedStoppedPositionMaximumMeasurableV1
import Theorems.hex_eb.hex_95.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedRewardAEMeasurableV1
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Theorems.hex_01.hex_c7.Thm_Kyprianou_Ch06_strictPassageStoppedObservableJointLaw
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Strong Markov at an a.s.-finite source stop, with the genuine stopped
time, position and running maximum as the past state. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let U := fun w => (T w, X (T w) w, max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w))
    let V := fun w u => X (T w + u) w - X (T w) w
    Measurable U ∧ Measurable V ∧
      P.map (fun w => (U w, V w)) = (P.map U).prod (P.map (fun w t => X t w)) := by
  intro T U V
  have hτ' : IsStoppingTime F τ := hτ.1
  have hX' := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
    P X hX.1
  obtain ⟨Y, hYj, hYX, _⟩ := Kyprianou.Ch04.ito43_levy_joint_version P X hX'
  have hNull (t : ℝ≥0) (C : Set Ω) (hC : P C = 0) : MeasurableSet[F t] C := by
    rw [hX.2.1 t]
    let N := toMeasurable P C
    have hNm : @MeasurableSet Ω mΩ N := measurableSet_toMeasurable P C
    have hN0 : P N = 0 := (measure_toMeasurable (μ := P) C).trans hC
    have hNC : C ⊆ N := subset_toMeasurable P C
    let mN := MeasurableSpace.generateFrom {B : Set Ω |
      ∃ N : Set Ω, @MeasurableSet Ω mΩ N ∧ P N = 0 ∧ B ⊆ N}
    have hm : @MeasurableSet Ω mN C := MeasurableSpace.measurableSet_generateFrom
      ⟨N, hNm, hN0, hNC⟩
    exact (show mN ≤ PerfCorrMSQ.natFiltr X t ⊔ mN from le_sup_right) C hm
  have hNullAmb (C : Set Ω) (hC : P C = 0) : MeasurableSet C :=
    F.le 0 C (hNull 0 C hC)
  have hTransfer {A : Type} [MeasurableSpace A]
      {f g : Ω → A} (hM : Measurable g) (hEq : g =ᵐ[P] f) : Measurable f := by
    let N : Set Ω := {w | ¬ g w = f w}
    have hN : P N = 0 := ae_iff.mp hEq
    intro C hC
    have hE : f ⁻¹' C = ((g ⁻¹' C) \ N) ∪ ((f ⁻¹' C) ∩ N) := by
      ext w
      by_cases hw : g w = f w <;> simp [N, hw]
    rw [hE]
    exact ((hM hC).diff (hNullAmb N hN)).union
      (hNullAmb _ (measure_mono_null inter_subset_right hN))
  have hAt {A : Ω → ℝ≥0} (hA : Measurable A) : Measurable (fun w => X (A w) w) := by
    apply hTransfer (hYj.comp (hA.prodMk measurable_id))
    filter_upwards [hYX] with w hw
    exact hw (A w)
  have hτm : Measurable τ := hτ'.measurable.mono hτ'.measurableSpace_le le_rfl
  have hTm : Measurable T := hτm.untopD _
  have hfinite (w : Ω) (hw : τ w ≠ ⊤) : τ w = (↑(T w) : WithTop ℝ≥0) := by
    change τ w = (↑((τ w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
    lift τ w to ℝ≥0 using hw with k
    rfl
  have hM : AEMeasurable (fun w => max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)) P := by
    have hG := sourceRussianStoppedRewardAEMeasurableV1 P F X ψ d S J 0 x hX hBV hx τ hτ.1
    apply (Real.measurable_log.comp_aemeasurable hG).congr
    filter_upwards [hτ.2] with w hw
    change Real.log (russianGain X 0 x τ w) = max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)
    unfold russianGain
    rw [hfinite w hw]
    simp
  have hUae : AEMeasurable U P := hTm.aemeasurable.prodMk ((hAt hTm).aemeasurable.prodMk hM)
  have hU : Measurable U := hTransfer hUae.measurable_mk hUae.ae_eq_mk.symm
  have hV : Measurable V := measurable_pi_lambda _ fun u =>
    (hAt (hTm.add_const u)).sub (hAt hTm)
  have hStopped (C : Set (ℝ≥0 × ℝ × ℝ)) (hC : MeasurableSet C) (s : ℝ≥0) :
      MeasurableSet[F s] (U ⁻¹' C ∩ {w | τ w ≤ (s : WithTop ℝ≥0)}) := by
    let c : Ω → WithTop ℝ≥0 := fun w => min (τ w) (s : WithTop ℝ≥0)
    let A : Ω → ℝ≥0 := fun w => (c w).untopD 0
    have hc (w : Ω) : c w = (↑(A w) : WithTop ℝ≥0) := by
      have hn : c w ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt (WithTop.coe_lt_top s))
      change c w = (↑((c w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
      lift c w to ℝ≥0 using hn with k
      rfl
    have hAb (w : Ω) : A w ≤ s := WithTop.coe_le_coe.mp ((hc w).symm ▸ min_le_right (τ w) _)
    have hAm : Measurable[F s] A :=
      ((hτ'.min_const s).measurable_of_le fun _ => min_le_right _ _).untopD _
    have hObs := sourceBoundedStoppedPositionMaximumMeasurableV1 P F X ψ d S J hX hBV
      x hx s A hAm hAb
    let U' := fun w => (A w, X (A w) w, max x (pathSupAt X (↑(A w) : WithTop ℝ≥0) w))
    have hU' : Measurable[F s] U' := hAm.prodMk hObs
    have hE : U ⁻¹' C ∩ {w | τ w ≤ (s : WithTop ℝ≥0)} =
        U' ⁻¹' C ∩ {w | τ w ≤ (s : WithTop ℝ≥0)} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      by_cases h : τ w ≤ (s : WithTop ℝ≥0)
      · have hAT : A w = T w := by simp only [A, c, min_eq_left h, T]
        have hUU : U' w = U w := by simp only [U, U', hAT]
        rw [hUU]
      · constructor <;> intro hw <;> exact (h hw.2).elim
    rw [hE]
    letI : MeasurableSpace Ω := F s
    exact (hU' hC).inter (hτ'.measurableSet_le s)
  have hLaw := Kyprianou.Ch06.strictPassageStoppedObservableJointLaw P F X hX' hX.2.1
    τ hτ' T hfinite U hU hStopped hV
  have hRest : P.restrict {w | τ w ≠ ⊤} = P := Measure.restrict_eq_self_of_ae_mem hτ.2
  rw [hRest] at hLaw
  exact ⟨hU, hV, hLaw⟩
