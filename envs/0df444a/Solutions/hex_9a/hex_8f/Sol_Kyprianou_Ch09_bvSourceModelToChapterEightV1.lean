-- Prove2me | solution 1 for Kyprianou.Ch09.bvSourceModelToChapterEightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:22:18.347525+00:00
-- url     : https://prove2.me/submissions/9efb3198-2f2c-424d-b272-370a81e67e34

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_56.hex_58.Thm_Kyprianou_Ch08_StageB_real_subordinator_zero_gaussian_triplet
import Theorems.hex_f2.hex_58.Thm_Kyprianou_Ch08_StageB_levyTripletLawAddDeterministicLinearDriftV1
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_0d.hex_65.Thm_Kyprianou_Ch09_sourceAffineMinusProcessV1

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Produce the actual Chapter 8 model on the same original space from the
bounded-variation Chapter 9 process, with no hypothesis on jump atoms. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hBV : Kyprianou.Ch09.B1.IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hNA : ¬ (∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X t w))) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = X ∧ D.gaussianCoefficient = 0 ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by
  let R : ℝ≥0 → Ω → ℝ := fun t w => d * (t : ℝ) - X t w
  let bridge (Y : ℝ≥0 → Ω → ℝ) (hY : LevyFoundations.IsLevyProcess Y P) :
      ProbabilityTheory.IsLevyProcess Y P :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge P Y hY
  have hR : ProbabilityTheory.IsLevyProcess R P :=
    bridge R (Kyprianou.Ch09.sourceAffineMinusProcessV1 P X hX.1 d)
  have hmX (t : ℝ≥0) : Measurable (X t) := by
    apply measurable_iff_comap_le.mpr
    have hsub : MeasurableSpace.comap (X t) inferInstance ≤ PerfCorrMSQ.natFiltr X t :=
      (le_iSup (fun _ : t ≤ t => MeasurableSpace.comap (X t) inferInstance) le_rfl).trans
        (le_iSup (fun u : ℝ≥0 => ⨆ _ : u ≤ t, MeasurableSpace.comap (X u) inferInstance) t)
    exact hsub.trans ((le_sup_left.trans_eq (hX.2.1 t).symm).trans (F.le t))
  have hmR (t : ℝ≥0) : Measurable (R t) := measurable_const.sub (hmX t)
  have hmono : ∀ᵐ w ∂P, Monotone (fun t => R t w) := by
    filter_upwards [hBV.2.2.2.1,hBV.2.2.2.2.1] with w hw hS
    have he : ∀ t, R t w = S t w := by
      intro t
      dsimp [R]
      rw [hw t]
      ring
    intro s t hst
    change R s w ≤ R t w
    rw [he s,he t]
    exact hS.2 s t hst
  obtain ⟨b,ν,hT,hPos,_⟩ :=
    Kyprianou.Ch08.StageB.real_subordinator_zero_gaussian_triplet P R hR hmR hmono
  let A : ℝ≥0 → Ω → ℝ := fun t w => -R t w
  obtain ⟨hRef,_⟩ := realLevyTripletReflectedV1 P R b 0 ν hT
  let νr : Measure ℝ := ν.map (fun z : ℝ => -z)
  have hνr : ProbabilityTheory.IsLevyMeasure νr := ⟨hRef.1,hRef.2.1⟩
  let T : ProbabilityTheory.LevyKhintchineTriple := ⟨-b,0,νr,hνr⟩
  have hNeg : νr (Set.Ici (0 : ℝ)) = 0 := by
    have ha : νr (Set.Ioi (0 : ℝ)) = 0 := by
      rw [show νr = ν.map (fun z : ℝ => -z) from rfl,
        Measure.map_apply measurable_neg measurableSet_Ioi]
      have he : (fun z : ℝ => -z) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext z
        simp
      rwa [he]
    have hset : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext x
      simp only [mem_Ici,mem_Ioi,mem_union,mem_singleton_iff]
      exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
    rw [hset]
    exact measure_union_null hRef.1 ha
  have hcA : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (A t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
    intro t ξ
    have hmA : Measurable (A t) := (hmR t).neg
    rw [MeasureTheory.charFun_apply_real, integral_map hmA.aemeasurable (by fun_prop)]
    have h1 (x : ℝ) : (ξ : ℂ) * (x : ℂ) * Complex.I =
        Complex.I * (↑(ξ * x) : ℂ) := by
      push_cast
      ring
    have h2 (x : ℝ) : ProbabilityTheory.levyCompensatedIntegrand ξ x =
        Complex.exp (Complex.I * (↑(ξ * x) : ℂ)) - 1 -
          (if |x| < 1 then Complex.I * (↑(ξ * x) : ℂ) else 0) := by
      have hArg : (x : ℂ) * (ξ : ℂ) * Complex.I =
          Complex.I * (↑(ξ * x) : ℂ) := by
        push_cast
        ring
      unfold ProbabilityTheory.levyCompensatedIntegrand
      rw [hArg]
      split_ifs <;> simp
    simp_rw [h1, Kyprianou.Ch01.levyTripleExponent, h2]
    exact hRef.2.2.2 t ξ
  have hcX : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent
        {T with drift := T.drift + d} ξ) := by
    intro t ξ
    have he : (fun w => A t w + d * (t : ℝ)) = X t := by
      funext w
      dsimp [A,R]
      ring
    simpa only [he] using
      Kyprianou.Ch08.StageB.levyTripletLawAddDeterministicLinearDriftV1 P A T hcA d t ξ
  let D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P := {
    X := X
    levy := bridge X hX.1
    triplet := {T with drift := T.drift + d}
    characteristic := hcX
    negativeJumps := hNeg
    gaussianCoefficient := 0
    gaussianNonnegative := le_rfl
    gaussianVarianceMatch := by simp [T]
    excludesNegativeSubordinator := hNA
  }
  refine ⟨D,rfl,rfl,?_⟩
  intro θ t hθ ht
  refine ⟨(hBV.2.2.1 θ hθ t).1,?_⟩
  change ψ θ = Real.log (∫ w, Real.exp (θ * X t w) ∂P) / (t : ℝ)
  rw [(hBV.2.2.1 θ hθ t).2,Real.log_exp]
  exact (eq_div_iff (ne_of_gt (show 0 < (t : ℝ) from ht))).2 (mul_comm _ _)
