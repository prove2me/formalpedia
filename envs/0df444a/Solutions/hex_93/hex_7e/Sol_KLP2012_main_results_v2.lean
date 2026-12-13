-- Prove2me | solution 1 for KLP2012.main_results_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:14:27.871214+00:00
-- url     : https://prove2.me/submissions/06912d45-054f-4ad2-ab3f-fd30ee5f1e9b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_ae.hex_29.Thm_KLP2012_lemma1
import Theorems.hex_4f.hex_19.Thm_KLP2012_lemma2
import Theorems.hex_c1.hex_bc.Thm_KLP2012_refraction_value
import Theorems.hex_85.hex_8c.Thm_KLP2012_lemma3_threshold_boundary_corrected
import Theorems.hex_c1.hex_97.Thm_KLP2012_lemma4
import Theorems.hex_39.hex_28.Thm_KLP2012_lemma5
import Theorems.hex_6b.hex_0f.Thm_KLP2012_lemma6
import Theorems.hex_65.hex_06.Thm_KLP2012_lemma7
import Theorems.hex_eb.hex_7d.Thm_KLP2012_theorem1
import Theorems.hex_91.hex_cd.Thm_KLP2012_example1
import Theorems.hex_1f.hex_79.Thm_KLP2012_corollary1_threshold_boundary_corrected
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W),
      Tendsto W (𝓝[>] (0 : ℝ))
        (𝓝 (if X.BoundedVariation then X.drift⁻¹ else 0)) ∧
      ((0 < X.σ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (2 / X.σ ^ 2))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) < ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (((X.ν (Iio (0 : ℝ))).toReal + q) / (X.drift ^ 2)))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) = ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0) atTop))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hcm : CompletelyMonotoneDensity X)
    (p : ℝ) (hp : IsRoot X.ψ q p),
      (∃ f : ℝ → ℝ, CompletelyMonotone f ∧
        ∀ x > (0 : ℝ),
          W x = (deriv X.ψ p)⁻¹ * Real.exp (p*x) - f x) ∧
      (∀ x > (0 : ℝ), 0 < deriv W x) ∧
      StrictConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x)) ∧
      IsGreatest (aMinimizers W) (aStar W) ∧
      (∀ x y : ℝ, 0 < x → x < y → y ≤ aStar W →
        deriv W y < deriv W x) ∧
      (∀ x y : ℝ, aStar W ≤ x → x < y →
        deriv W x < deriv W y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (b : ℝ) (hb : 0 ≤ b) (hpos : 0 < hFunction Wtilde W q δ φ b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U),
      (∀ x ≥ (0 : ℝ),
        strategyValue X q x δ (refractionRate b δ (U x)) =
          refractionValue Wtilde W q δ φ b x) ∧
      (∀ x ≥ (0 : ℝ), x ≤ b →
        refractionValue Wtilde W q δ φ b x =
          W x / hFunction Wtilde W q δ φ b)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a),
      IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      0 ≤ bStar Wtilde W q δ φ ∧
      bStar Wtilde W q δ φ ≤ a ∧
      (0 < a → bStar Wtilde W q δ φ < a) ∧
      (∀ b : ℝ, 0 ≤ b → b < bStar Wtilde W q δ φ →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b : ℝ, bStar Wtilde W q δ φ < b →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b > (0 : ℝ),
        deriv (fun y => hFunction Wtilde W q δ φ y) b =
          φ * (hFunction Wtilde W q δ φ b - deriv W b)) ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hsmooth : SufficientlySmooth X v)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hHJB : generatorHJB X q δ v),
      ∀ x ≥ (0 : ℝ), v x = optimalValue X q δ x) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (hb : IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ)),
      SufficientlySmooth X (refractionValue Wtilde W q δ φ
      (bStar Wtilde W q δ φ))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b),
      generatorIdentities X q δ b (refractionValue Wtilde W q δ φ b) ∧
      (generatorHJB X q δ (refractionValue Wtilde W q δ φ b) ↔
        derivativeCondition b (refractionValue Wtilde W q δ φ b))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b),
      derivativeCondition b (refractionValue Wtilde W q δ φ b)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U)
    (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (refractionRate b δ (U x)) = refractionValue Wtilde W q δ φ b x),
      RefractionOptimal X q δ b U) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (W Wtilde : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hWt : IsScale (fun θ => X.ψ θ - (2059/100)*θ) (1/10) Wtilde)
    (hBV : X.BoundedVariation) (hc : X.drift = 2067/100)
    (hdensity : LevyDensity X (fun z => 10*z*Real.exp (-z)))
    (hψ : ∀ θ ≥ (0 : ℝ),
      X.ψ θ = (2067/100)*θ - 10*(1-((1+θ)⁻¹)^2))
    (p φ : ℝ)
    (hp : IsRoot X.ψ (1/10) p)
    (hφ : IsRoot (fun θ => X.ψ θ - (2059/100)*θ) (1/10) φ),
      (∀ x > (0 : ℝ), 0 < iteratedDeriv 2 W x) ∧
      (∀ b ≥ (0 : ℝ), ∀ y > b,
        hFunction Wtilde W (1/10) (2059/100) φ b <
          hFunction Wtilde W (1/10) (2059/100) φ y) ∧
      bStar Wtilde W (1/10) (2059/100) φ = 0 ∧
      1 < deriv (refractionValue Wtilde W (1/10) (2059/100) φ 0) (315/100) ∧
      (∀ b ≥ (0 : ℝ), ∀ U : ℝ → ℝ≥0 → Ω → ℝ,
        RefractionFamily X (2059/100) b U →
          ¬ (∀ x ≥ (0 : ℝ),
            strategyValue X (1/10) x (2059/100)
              (refractionRate b (2059/100) (U x)) =
              optimalValue X (1/10) (2059/100) x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a),
      IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      bStar Wtilde W q δ φ ≤ a ∧
      (0 < a → bStar Wtilde W q δ φ < a) ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤)))) := by
  exact ⟨@KLP2012.lemma1,
    @KLP2012.lemma2,
    @KLP2012.refraction_value,
    @KLP2012.lemma3_threshold_boundary_corrected,
    @KLP2012.lemma4,
    @KLP2012.lemma5,
    @KLP2012.lemma6,
    @KLP2012.lemma7,
    @KLP2012.theorem1,
    @KLP2012.example1,
    @KLP2012.corollary1_threshold_boundary_corrected⟩
