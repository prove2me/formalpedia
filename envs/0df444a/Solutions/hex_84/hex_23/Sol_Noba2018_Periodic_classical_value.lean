-- Prove2me | solution 1 for Noba2018.Periodic.classical_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:16:13.522879+00:00
-- url     : https://prove2.me/submissions/ed41dc84-9434-455e-b6cc-331bbcafdb89

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_61.hex_56.Thm_Noba2018_Periodic_classical_candidate_generator
import Theorems.hex_82.hex_30.Thm_Noba2018_Periodic_Bridges_classicalScaleDerivativePositiveFromMixture
import Theorems.hex_66.hex_93.Thm_Noba2018_Periodic_Bridges_classicalCandidateC2FromScale
import Theorems.hex_cb.hex_b8.Thm_Noba2018_Periodic_Bridges_classicalCandidateUnitSlope
import Theorems.hex_e7.hex_51.Thm_Noba2018_Periodic_Bridges_classicalCandidateGeneratorBelow
import Theorems.hex_7f.hex_bd.Thm_Noba2018_Periodic_Bridges_actualScaleHarmonicNoStanding
import Theorems.hex_3f.hex_f1.Thm_Noba2018_Periodic_Bridges_classicalCofinalExpectedBudgetUpper
import Theorems.hex_01.hex_68.Thm_Noba2018_Periodic_Bridges_classicalBarrierLower
import Mathlib.Tactic.NormNum
import Theorems.hex_ad.hex_21.Thm_Noba2018_Periodic_Bridges_classicalCofinalSourceUpperClocks
import Theorems.hex_35.hex_e0.Thm_Noba2018_Periodic_Bridges_classicalStoppedBudgetOfHJB
import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_2d.hex_03.Thm_AvramDividend_Classical_ruinTime_stopping_rightCont_filtration
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.Bridges
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Actual cofinal expected terminal-plus-cash budgets under the right
classical HJB hypotheses, for arbitrary original admissible dividends. -/
private theorem cofinalBudgetLocal
    (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    (q : ℝ) (hq : 0 ≤ q) (f : ℝ → ℝ)
    (hf0 : 0 ≤ f 0) (hfz : ∀ t < 0, f t = 0)
    (hfC : ContinuousOn f (Ici 0)) (hfS : KLP2012.SufficientlySmooth X f)
    (hfG : ∀ t > 0, Noba2018.Periodic.discountedGenerator X q f t ≤ 0)
    (hf' : ∀ t > 0, 1 ≤ deriv f t) :
    ∀ x ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ, IsAdmissible X x D →
      ∃ S : ℕ → Ω → ℝ≥0∞,
        (∀ k, IsStoppingTime 𝓕.rightCont (S k)) ∧
        (∀ ω, Monotone (fun k => S k ω)) ∧
        (∀ ω, (⨆ k : ℕ, S k ω) = ⊤) ∧
        ∀ n k : ℕ,
          let τ := fun ω => (min (min (ruinTime X x D ω) (n : ℝ≥0∞)) (S k ω)).toNNReal
          let W := fun ω => if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (τ ω) ω - rightLimit D (τ ω) ω
            else riskProcess X x D (τ ω) ω
          let Cash := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
            ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
          let Term := fun ω => Real.exp (-(q * (τ ω : ℝ))) * f (W ω)
          Integrable Term P ∧ Integrable Cash P ∧
            (∫ ω, Term ω + Cash ω ∂P) ≤ f x := by
  intro x hx D hD
  have hfC₁ : ContDiffOn ℝ 1 f (Ioi 0) := by
    by_cases h : X.BoundedVariation
    · exact hfS.1 h
    · exact (hfS.2 h).of_le (by norm_num)
  have hfBand : MonotoneOn f (Ici 0) := by
    have H := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hfC
      (by rw [interior_Ici]; exact hfC₁.differentiableOn (by norm_num))
      (C := 1) (fun y hy => hf' y (by simpa only [interior_Ici,mem_Ioi] using hy))
    intro a ha b hb hab
    have h := H a ha b hb hab
    rw [one_mul] at h
    linarith
  have hfNN (t : ℝ) : 0 ≤ f t := by
    by_cases ht : 0 ≤ t
    · exact hf0.trans (hfBand (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
    · rw [hfz _ (lt_of_not_ge ht)]
  have hfMono : Monotone f := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hfBand ha (ha.trans hab) hab
    · rw [hfz _ (lt_of_not_ge ha)]
      exact hfNN _
  let S := fun k : ℕ => twoSidedExitUpTime X ((k : ℝ)+1)
  obtain ⟨hS,hSm,hTop,hSB⟩ := classicalCofinalSourceUpperClocks X
  refine ⟨S,hS,hSm,hTop,?_⟩
  intro n k
  let σ := fun ω => min (min (ruinTime X x D ω) (n : ℝ≥0∞)) (S k ω)
  let θ := fun ω => (σ ω).toNNReal
  have hσfin (ω : Ω) : σ ω ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ((min_le_left _ _).trans (min_le_right _ _))
  have hθeq (ω : Ω) : (θ ω : ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal (hσfin ω)
  have hθL (ω : Ω) : (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω := by
    rw [hθeq]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hθS (ω : Ω) : (θ ω : ℝ≥0∞) ≤ S k ω := by rw [hθeq]; exact min_le_right _ _
  have hθn (ω : Ω) : θ ω ≤ (n : ℝ≥0) := by
    apply ENNReal.coe_le_coe.mp
    rw [hθeq]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hσstop : IsStoppingTime 𝓕.rightCont σ :=
    ((ruinTime_stopping_rightCont_filtration X x D hD.1).min_const (n : ℝ≥0)).min (hS k)
  have hθStop : IsStoppingTime 𝓕 (fun ω => (θ ω : ℝ≥0∞)) := by
    rw [funext hθeq, ← Filtration.IsRightContinuous.eq (𝓕 := 𝓕)]
    exact hσstop
  let R := x + (k : ℝ) + 1
  have hR : ∀ ω t, t ≤ θ ω → x + X.X t ω ≤ R := by
    intro ω t ht
    have H := hSB ω k t ((ENNReal.coe_le_coe.mpr ht).trans (hθS ω))
    dsimp [R]
    linarith
  have hB := classicalStoppedBudgetOfHJB X D x R q hq hD ((n : ℝ≥0)+1)
    (by positivity) θ hθStop (fun ω => (hθn ω).trans (by simp)) hθL
    hR (by dsimp [R]; positivity) f hfNN hfMono hfz hfC hfS hfG hf'
  have he (ω : Ω) : x + X.X (θ ω) ω - classicalFrozenPaid X D x ω (θ ω) (θ ω) =
      if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω else riskProcess X x D (θ ω) ω := by
    simp only [classicalFrozenPaid,lt_irrefl,if_false]
    split_ifs <;> rfl
  change _ ∧ _ ∧ _
  simpa only [he,neg_mul] using hB
end

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ x ≥ 0, valueFunction L q x =
      ENNReal.ofReal (barrierValue W (classicalBarrier W) x) := by
  letI : 𝓕.IsRightContinuous := hL.2.1
  let c := classicalBarrier W
  let w := vcstar W
  obtain ⟨_,_,hWC,_,_,_,_,_,_⟩ := remark3_2 L hL q r hq hr W V hW hV hcm
  have hW1 : ContDiffOn ℝ 1 W (Ioi 0) := hWC.of_le (by simp)
  have hW2 : ContDiffOn ℝ 2 W (Ioi 0) := hWC.of_le (by simp)
  obtain ⟨hSlope,hSlope0⟩ := Noba2018.Periodic.Bridges.classicalScaleDerivativePositiveFromMixture L hL q hq W hW hcm
  have hC := Noba2018.Periodic.Bridges.classicalCandidateC2FromScale W hWC hSlope
  obtain ⟨h0,hCont,_,hNeg,hOne⟩ := Noba2018.Periodic.Bridges.classicalCandidateUnitSlope
    W (hW.2.1 0 le_rfl) hW.2.2.1 hW1 hSlope hSlope0.le hC
  have hSmooth : KLP2012.SufficientlySmooth L w :=
    ⟨fun _ => hC.of_le (by norm_num),fun _ => hC⟩
  have hν : L.ν ≪ volume := by
    obtain ⟨f,hf,_⟩ := hcm
    rw [hf.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hH := Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding L hL q hq W hW hν hW2
  have hGen (x : ℝ) (hx : 0 < x) :
      L.GeneratorIntegrable w x ∧ discountedGenerator L q w x ≤ 0 := by
    by_cases h : x ≤ c
    · have hp : 0 < c := hx.trans_le h
      have hF : scaleDeriv W c = ((deriv W c : ℝ) : EReal) := by
        simp [scaleDeriv,hp.ne']
      obtain ⟨hi,hg⟩ := Noba2018.Periodic.Bridges.classicalCandidateGeneratorBelow
        L q W hW.1 hW2 hC (deriv W c) hF hH x hx h
      exact ⟨hi,hg.le⟩
    · exact (classical_candidate_generator L hL q r hq hr W V hW hV hcm).2.2.1 x (lt_of_not_ge h)
  have hBud := cofinalBudgetLocal
    L q hq.le w h0 hNeg hCont hSmooth (fun x hx => (hGen x hx).2) hOne
  have hu := Noba2018.Periodic.Bridges.classicalCofinalExpectedBudgetUpper L q hq w
    h0 hCont hNeg ⟨hSmooth.2,hSmooth.1⟩ hGen hOne hBud
  have hl := Noba2018.Periodic.Bridges.classicalBarrierLower L hL q hq W hW hW1
  intro x hx
  exact le_antisymm (hu x hx) (hl x hx)
