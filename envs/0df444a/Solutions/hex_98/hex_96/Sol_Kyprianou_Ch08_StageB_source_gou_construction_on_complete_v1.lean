-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_construction_on_complete_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:22:41.619389+00:00
-- url     : https://prove2.me/submissions/a4f1f3b8-527f-47db-b0b5-f020960de90b

import Definitions.hex_73.hex_10.Def_Kyprianou_Ch08_GOUCompletion_v4
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_43.hex_8b.Thm_Kyprianou_Ch08_StageB_gouItoApproxPathwiseRepresentationV1
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

private theorem completedMeasurableLimit (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) (m₀ : MeasurableSpace Ω) (hle : m₀ ≤ m)
    (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[m₀] A)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Measurable[m₀] (f n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Measurable[m₀] g := by
  have hz := ae_iff.mp hlim
  let _ : MeasurableSpace Ω := m₀
  let Q : Measure Ω := P.trim hle
  have : Q.IsComplete := ⟨fun s hs => hNull s
    (le_antisymm ((le_trim hle).trans hs.le) (zero_le : 0 ≤ P s))⟩
  have hQ : ∀ᵐ ω ∂Q, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
    apply ae_iff.mpr
    exact Eq.trans (trim_measurableSet_eq hle (hNull _ hz)) hz
  exact (aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hf n).aemeasurable) hQ).nullMeasurable.measurable_of_complete

theorem solution : sourceGOUConstructionOnCompleteObligation := by
  intro Ω m P hP hComplete D c hc
  obtain ⟨F, hF, hRight, hNull, hPast⟩ :=
    sourceCompletedNaturalGOUFiltrationV1 Ω P D
  let I : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (c * (t : ℝ)) * D.X t ω -
    ∫ s in (0 : ℝ)..(t : ℝ), c * Real.exp (c * (s.toNNReal : ℝ)) * D.X s.toNNReal ω
  have hMesh (t : ℝ≥0) (n : ℕ) : Measurable[F t] (gouItoApprox D.X c n t) := by
    let z : ℕ → ℝ≥0 := fun k => t * ((k : ℝ≥0) / ((n+1 : ℕ) : ℝ≥0))
    have hz (k : ℕ) (hk : k ≤ n+1) : z k ≤ t := by
      have hn : 0 < ((n+1 : ℕ) : ℝ≥0) := by positivity
      have hq : (k : ℝ≥0) / ((n+1 : ℕ) : ℝ≥0) ≤ 1 :=
        (div_le_iff₀ hn).2 (by simpa only [one_mul] using
          (Nat.cast_le.mpr hk : (k : ℝ≥0) ≤ ((n+1 : ℕ) : ℝ≥0)))
      simpa only [z, mul_one] using mul_le_mul_of_nonneg_left hq (zero_le : 0 ≤ t)
    change Measurable[F t] (fun ω => ∑ k ∈ Finset.range (n+1),
      Real.exp (c * (t : ℝ) * ((k : ℝ) / (n + 1))) *
        (D.X (z (k+1)) ω - D.X (z k) ω))
    refine Finset.measurable_sum _ (fun k hk => ?_)
    have hlt := Finset.mem_range.mp hk
    exact measurable_const.mul ((hPast _ t (hz _ (Nat.succ_le_of_lt hlt))).sub
      (hPast _ t (hz _ hlt.le)))
  have hAE (t : ℝ≥0) : ∀ᵐ ω ∂P,
      Tendsto (fun n => gouItoApprox D.X c n t ω) atTop (𝓝 (I t ω)) := by
    filter_upwards [D.levy.cadlag_ae] with ω hω
    exact gouItoApproxPathwiseRepresentationV1 (fun s => D.X s ω) hω
      (congrFun D.levy.start_zero ω) c hc t
  have hI : IsGouItoIntegral P D.X c I := by
    refine ⟨hc, ?_⟩
    intro t ε hε
    have hPr := tendstoInMeasure_of_tendsto_ae (μ := P)
      (fun n => ((hMesh t n).mono (F.le t) le_rfl).aestronglyMeasurable) (hAE t)
    have he := hPr (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    simpa only [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] using he
  have hAd : HasGOUAdaptedIntegral F I := by
    intro t
    exact completedMeasurableLimit Ω P (F t) (F.le t) (hNull t)
      (fun n => gouItoApprox D.X c n t) (I t) (hMesh t) (hAE t)
  have hCad : HasAlmostSureCadlagIntegral P I := by
    filter_upwards [D.levy.cadlag_ae] with ω hω
    intro t
    have ht := (gouExponentialPathCorrectionCadlagV1 (fun s => D.X s ω) hω c).2 t
    exact ⟨ht.1, fun _ => ht.2⟩
  refine ⟨hc, ⟨{
    driver := D
    meanReversion := c
    positiveMeanReversion := hc
    filtration := F
    filtrationIsCompletedNatural := hF
    filtrationRightContinuous := hRight
    stochasticIntegral := I
    integralIsIto := hI
    integralAdapted := hAd
    integralCadlag := hCad
  }, rfl, rfl⟩⟩
