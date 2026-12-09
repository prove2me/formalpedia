-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.verificationFromSmoothSuperCandidateApprox
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:06:01.279399+00:00
-- url     : https://prove2.me/submissions/77cf4f97-dff6-4bce-94df-e437e1df6b87

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_f8.hex_c8.Thm_Renaud2019_Parisian_Bridges_verificationOfFiniteHorizonOccupationBudget
import Theorems.hex_c4.hex_97.Thm_Renaud2019_Parisian_Bridges_actualMaskedSmoothFiniteBudget
import Theorems.hex_4d.hex_2e.Thm_Renaud2019_Parisian_Bridges_actualBandMaskExhaustion
import Theorems.hex_99.hex_11.Thm_Renaud2019_Parisian_Bridges_finiteCashFromExtendingMasks
import Theorems.hex_a9.hex_14.Thm_Renaud2019_Parisian_Bridges_compactSmoothNormalisation
import Theorems.hex_0d.hex_50.Thm_Renaud2019_Parisian_Bridges_levyGeneratorScalesTest
import Theorems.hex_36.hex_3c.Thm_Renaud2019_Parisian_Bridges_actualOccupationBandData
import Theorems.hex_9d.hex_9c.Thm_Renaud2019_Parisian_Bridges_nestedBandLeftMeasurable
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (f : ℝ → ℝ)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (hD : RealisesValue L p q f D)
    (hInt : ∀ (x : ℝ) (D' : ℝ≥0 → Ω → ℝ), IsParisianPolicy L x D' →
      ∀ t : ℝ≥0, Integrable (D' t) P)
    (hApprox : ∀ (x R : ℝ), |x| < R →
      ∃ (g : ℕ → ℝ → ℝ) (A : ℕ → ℝ),
        Tendsto (fun n => g n x) atTop (𝓝 (f x)) ∧ ∀ n,
        R ≤ A n ∧ ContDiff ℝ 2 (g n) ∧ (∀ y, 0 ≤ g n y) ∧
        (∀ y ≤ -(A n), g n y = 0) ∧ (∀ y ≥ A n, g n y = 0) ∧
        (∀ y ∈ Icc (-R) R, L.generator (g n) y ≤ (q+(if y < 0 then p else 0))*g n y) ∧
        (∀ y ∈ Icc 0 R, 1 ≤ deriv (g n) y)) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by
  classical
  apply Renaud2019.Parisian.Bridges.verificationOfFiniteHorizonOccupationBudget L hL p q hp hq f D hD
  intro x D' hD' T₀
  let T := (T₀:ℝ)+1
  have hT : 0 < T := by dsimp [T]; positivity
  let R (n : ℕ) := |x|+(n:ℝ)+1
  have hR (n : ℕ) : |x| < R n := by dsimp [R]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
  let U := riskProcess L x D'
  let B (s : ℝ) (ω : Ω) := Real.exp (-q*(max 0 s)-p*(negativeOccupation U s.toNNReal ω).toReal)
  let w (ω : Ω) (t : ℝ) := ENNReal.ofReal (B t ω)
  let S (n : ℕ) (s : ℝ) : Set Ω := {ω | U s.toNNReal ω ∈ Icc (-R n) (R n) ∧
      ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R n) (R n)}
  let C (n : ℕ) (ω : Ω) := {(0:ℝ)} ∪ {t : ℝ | t ∈ Ioc 0 T ∧ ∀ s<t, ω ∈ S n s}
  have hw (t : ℝ) (ω : Ω) (ht : 0 ≤ t) :
      w ω t = ENNReal.ofReal (Real.exp (-q*t-p*(negativeOccupation U t.toNNReal ω).toReal)) := by
    simp [w,B,max_eq_right ht]
  have hC (ω : Ω) := Renaud2019.Parisian.Bridges.actualBandMaskExhaustion L D' x T hD'.1 hT.le ω
  suffices H : (∫⁻ ω, ∫⁻ t in Icc (0:ℝ) T,w ω t ∂dividendMeasure D' ω ∂P) ≤ ENNReal.ofReal (f x) by
    refine le_trans (lintegral_mono ?_) H
    intro ω
    apply le_of_eq
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact (hw t ω ht.1).symm
  apply Renaud2019.Parisian.Bridges.finiteCashFromExtendingMasks P (dividendMeasure D') w T C
    (fun ω => (hC ω).1) (fun ω => (hC ω).2)
  · intro n
    obtain ⟨⟨_,hSa,_⟩,⟨hmB,_,_,_,_,_⟩,_,_⟩ :=
      Renaud2019.Parisian.Bridges.actualOccupationBandData L D' x p q (R n) hD' hp.le hq (hR n)
    have hSm (s : ℝ) : MeasurableSet (S n s) := (𝓕.le _) _ (hSa s)
    have hSM := Renaud2019.Parisian.Bridges.nestedBandLeftMeasurable (S n)
      (Renaud2019.Parisian.Bridges.actualOccupationBandData L D' x p q (R n) hD' hp.le hq (hR n)).1.1 hSm
    let A : Set (ℝ × Ω) := {z | z.1 = 0 ∨ z.1 ∈ Ioc (0:ℝ) T ∧ ∀ s<z.1, z.2 ∈ S n s}
    have hA : MeasurableSet A := (measurable_fst (measurableSet_singleton (0:ℝ))).union
      ((measurable_fst measurableSet_Ioc).inter hSM)
    obtain ⟨κ,hκ,hKd⟩ := dividendMeasure_global_sfinite_kernel_exists D' hD'.1
    letI : IsSFiniteKernel κ := hκ
    let w₀ := (Prod.swap ⁻¹' A).indicator (Function.uncurry w)
    have hW : Measurable w₀ := ((hmB.comp measurable_swap).ennreal_ofReal).indicator (measurable_swap hA)
    have he (ω : Ω) : (∫⁻ t in C n ω,w ω t ∂dividendMeasure D' ω) = ∫⁻ t,w₀ (ω,t) ∂κ ω := by
      have h : MeasurableSet (C n ω) := (measurable_id.prodMk measurable_const) hA
      rw [← lintegral_indicator h,← hKd]; rfl
    simp_rw [he]
    exact hW.lintegral_kernel_prod_right'
  · intro m
    obtain ⟨g,A,hlim,hg⟩ := hApprox x (R m) (hR m)
    have H (n : ℕ) :
        (∫⁻ ω, ∫⁻ t in C m ω,w ω t ∂dividendMeasure D' ω ∂P) ≤ ENNReal.ofReal (g n x) := by
      obtain ⟨hRA,hgC,hgN,hgL,hgR,hgHJ,hgGr⟩ := hg n
      obtain ⟨c,hc,hcC,hcB,hcL,hcR,M,hM,hd,hLip⟩ :=
        Renaud2019.Parisian.Bridges.compactSmoothNormalisation (g n) (A n)
          ((abs_nonneg x).trans ((hR m).le.trans hRA)) hgC hgN hgL hgR
      have HJ (y : ℝ) (hy : y ∈ Icc (-(R m)) (R m)) :
          L.generator (fun z => c*g n z) y ≤ (q+(if y < 0 then p else 0))*(c*g n y) := by
        rw [Renaud2019.Parisian.Bridges.levyGeneratorScalesTest L (g n) c y]
        exact (mul_le_mul_of_nonneg_left (hgHJ y hy) hc.le).trans_eq (by ring)
      have HGr (y : ℝ) (hy : y ∈ Icc (0:ℝ) (R m)) : c ≤ deriv (fun z => c*g n z) y := by
        rw [deriv_const_mul_field]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgGr y hy) hc.le
      have H₀ := Renaud2019.Parisian.Bridges.actualMaskedSmoothFiniteBudget L D' x p q T (R m) (A n) c
        hD' hp.le hq hT (hR m) hRA hc (hInt x D' hD' _) (hInt x D' hD' _)
        (fun z => c*g n z) hcC hcB hcL hcR HJ HGr M hM hd hLip
      change _ ≤ ENNReal.ofReal ((c*g n x)/c) at H₀
      simpa only [mul_div_cancel_left₀ _ hc.ne'] using H₀
    exact ge_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall H)
