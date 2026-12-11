-- Prove2me | solution 1 for Loeffen2008.Full.main_results
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:13:21.251071+00:00
-- url     : https://prove2.me/submissions/1699e6d4-7a76-4de0-894f-5ec94f261a0d

import Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
import Theorems.hex_e3.hex_8b.Thm_Loeffen2008_Full_lemma_four
import Theorems.hex_bc.hex_3e.Thm_Loeffen2008_Full_lemma_five
import Theorems.hex_84.hex_be.Thm_Loeffen2008_Full_theorem_two
import Theorems.hex_6d.hex_41.Thm_Loeffen2008_Full_theorem_three
import Theorems.hex_06.hex_ec.Thm_Loeffen2008_Full_example_densities
import Theorems.hex_8d.hex_a1.Thm_Loeffen2008_Full_erlang_scale_formula
import Theorems.hex_67.hex_c9.Thm_Loeffen2008_Full_erlang_numerical_certificates
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
  [𝓕.IsRightContinuous]
  (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
  (q : ℝ) (hq : 0 < q)
  (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
  (hreg : ContDiffOn ℝ 1 W (Ioi 0)),
    ∀ a x : ℝ, 0 ≤ a → 0 ≤ x →
    IsAdmissible X x (barrierStrategy X x a) ∧
    dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x)) ∧
(∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
  [𝓕.IsRightContinuous]
  (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
  (q : ℝ) (hq : 0 < q)
  (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
  (hadm : ∀ x : ℝ, 0 ≤ x → IsAdmissible X x (D x))
  (hvalue : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x ∧
    dividendValue X q x (D x) = ENNReal.ofReal (v x))
  (hzero : ∀ x < (0 : ℝ), v x = 0)
  (hcont : ContinuousOn v (Ici 0))
  (hreg : ContDiffOn ℝ 1 v (Ioi 0))
  (hreg2 : ¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0))
  (hHJB : ∀ x > (0 : ℝ), X.GeneratorIntegrable v x ∧
    max (X.generator v x - q * v x) (1 - deriv v x) ≤ 0),
    ∀ x : ℝ, valueFunction X q x = ENNReal.ofReal (v x)) ∧
(∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
  [𝓕.IsRightContinuous]
  (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
  (q : ℝ) (hq : 0 < q)
  (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
  (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
    (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))),
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
  let a := sSup S
  IsGreatest S a ∧
    ((∀ x : ℝ, a < x → X.GeneratorIntegrable (barrierValue W a) x ∧
      X.generator (barrierValue W a) x - q * barrierValue W a x ≤ 0) →
      (∀ x : ℝ, 0 ≤ x →
    IsAdmissible X x (barrierStrategy X x a) ∧
    dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
    valueFunction X q x = dividendValue X q x (barrierStrategy X x a)))) ∧
(∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
  [𝓕.IsRightContinuous]
  (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
  (q : ℝ) (hq : 0 < q)
  (W : ℝ → ℝ) (hW : IsScaleFunction X q W),
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
  let a := sSup S
  ((ContDiffOn ℝ 1 W (Ioi 0) ∧
    (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))) →
    IsGreatest S a ∧ (MonotoneOn (scaleDeriv W) (Ici a) → (∀ x : ℝ, 0 ≤ x →
    IsAdmissible X x (barrierStrategy X x a) ∧
    dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
    valueFunction X q x = dividendValue X q x (barrierStrategy X x a)))) ∧
(∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
  [𝓕.IsRightContinuous]
  (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
  (q : ℝ) (hq : 0 < q)
  (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
  (μ : ℝ → ℝ) (hμ : ContDiffOn ℝ ⊤ μ (Ioi 0))
  (hcm : ∀ (n : ℕ) (x : ℝ), 0 < x →
    0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n μ (Ioi 0) x)
  (hdensity : X.ν = volume.withDensity
    (fun z : ℝ => if z < 0 then ENNReal.ofReal (μ (-z)) else 0)),
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
  let a := sSup S
  IsGreatest S a ∧ ContDiffOn ℝ ⊤ W (Ioi 0) ∧
    StrictConvexOn ℝ (Ioi 0) (deriv W) ∧
    MonotoneOn (scaleDeriv W) (Ici a) ∧
    (∀ x : ℝ, 0 ≤ x →
    IsAdmissible X x (barrierStrategy X x a) ∧
    dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
    valueFunction X q x = dividendValue X q x (barrierStrategy X x a))) ∧
((∀ l α : ℝ, 0 < l → 0 < α → α < 2 →
    (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) x)) ∧
  (∀ l α β : ℝ, 0 < l → 0 < β → -1 ≤ α → α < 2 →
    (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) x)) ∧
  (∀ c r : ℝ, 0 < c → 0 < r → r < 1 →
    (ContDiffOn ℝ ⊤ (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) x)) ∧
  (∀ α : ℝ, 0 < α →
    (ContDiffOn ℝ ⊤ (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) x)) ∧
  (∀ (m : ℕ) (A β : Fin m → ℝ), (∀ j, 0 < A j ∧ 0 < β j) →
    (∑ j, A j) = 1 →
    (ContDiffOn ℝ ⊤ (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) x))) ∧
(∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
  [𝓕.IsRightContinuous]
  (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
  (q : ℝ) (hq : 0 < q)
  (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
  (c l α σ : ℝ) (hl : 0 < l) (hα : 0 < α) (hσ : 0 < σ)
  (hψ : ∀ u : ℝ, 0 ≤ u →
    X.ψ u = c*u-l+l*α^2/(α+u)^2+σ^2*u^2/2)
  (θ : Fin 4 → ℂ) (hdist : Function.Injective θ)
  (hfactor : ∀ u : ℂ,
    ((c:ℂ)*u-(l:ℂ)-(q:ℂ)+(σ:ℂ)^2*u^2/2)*((α:ℂ)+u)^2 +
      (l:ℂ)*(α:ℂ)^2 =
    (σ:ℂ)^2/2 * ∏ j, (u-θ j)),
    ∀ x : ℝ, 0 ≤ x →
    W x = (∑ j : Fin 4,
      ((α:ℂ)+θ j)^2 /
        ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k)) *
        Complex.exp (θ j*(x:ℂ))).re) ∧
(∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
  [𝓕.IsRightContinuous]
  (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
  (q : ℝ) (hq : 0 < q)
  (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
  (hdiscount : q = 1/10) (s : ℝ) (hs : X.σ = s)
  (hcases : s = 7/5 ∨ s = 2)
  (hψ : ∀ u : ℝ, 0 ≤ u →
    X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2),
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
  let a := sSup S
  IsGreatest S a ∧
  (s = 7/5 → a ∈ Ioo (3/10 : ℝ) (1/2) ∧
    ¬ MonotoneOn (scaleDeriv W) (Ici a) ∧
    ∃ x : ℝ, a < x ∧ X.GeneratorIntegrable (barrierValue W a) x ∧
      0 < X.generator (barrierValue W a) x - q * barrierValue W a x) ∧
  (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a))) := by
  exact ⟨@Loeffen2008.Full.proposition_one,
    @Loeffen2008.Full.lemma_four,
    @Loeffen2008.Full.lemma_five,
    @Loeffen2008.Full.theorem_two,
    @Loeffen2008.Full.theorem_three,
    @Loeffen2008.Full.example_densities,
    @Loeffen2008.Full.erlang_scale_formula,
    @Loeffen2008.Full.erlang_numerical_certificates⟩
