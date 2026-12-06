-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourcePositiveDiscountWh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:53:34.796775+00:00
-- url     : https://prove2.me/submissions/43f2a2c3-26c9-454e-89a8-23b4aba2f432

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_8d.hex_ca.Thm_Kyprianou_Ch09_McKean_sourceAvramInfimumWhBridge
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Mathlib.Probability.Moments.MGFAnalytic


open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- Continue the pole-free infimum transform identity from the
strict subroot interval; differentiating at its vanishing factor
gives the removable critical moment. -/
private theorem actualPositiveInfimumAnalyticContinuation (ψ m : ℝ → ℝ) (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hψ : AnalyticOnNhd ℝ ψ (Ioi 0)) (hm : AnalyticOnNhd ℝ m (Ioi 0))
    (hLocal : ∀ θ : ℝ, 0 < θ → θ < φ →
      φ * (q - ψ θ) * m θ = q * (φ - θ)) :
    (∀ θ : ℝ, 0 < θ → φ * (q - ψ θ) * m θ = q * (φ - θ)) ∧
      (∀ θ : ℝ, 0 < θ → q = ψ θ → 0 < deriv ψ θ →
        m θ = q / (φ * deriv ψ θ)) := by
  let A := fun θ => φ * (q - ψ θ) * m θ
  let B := fun θ : ℝ => q * (φ - θ)
  have hA : AnalyticOnNhd ℝ A (Ioi 0) :=
    (analyticOnNhd_const.mul (analyticOnNhd_const.sub hψ)).mul hm
  have hB : AnalyticOnNhd ℝ B (Ioi 0) :=
    analyticOnNhd_const.mul (analyticOnNhd_const.sub analyticOnNhd_id)
  let b := φ / 2
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hbφ : b < φ := by dsimp [b]; linarith
  have hNearRoot : ∀ᶠ θ in 𝓝 b, θ ∈ Ioo 0 φ := Ioo_mem_nhds hb0 hbφ
  have he : A =ᶠ[𝓝 b] B := hNearRoot.mono fun θ hθ => hLocal θ hθ.1 hθ.2
  have hE : EqOn A B (Ioi 0) := hA.eqOn_of_preconnected_of_eventuallyEq
    (hU := (convex_Ioi (0 : ℝ)).isPreconnected) hB hb0 he
  refine ⟨fun θ hθ => hE hθ, ?_⟩
  intro θ hθ hEq hψpos
  have hDψ : HasDerivAt ψ (deriv ψ θ) θ := (hψ θ hθ).differentiableAt.hasDerivAt
  have hDm : HasDerivAt m (deriv m θ) θ := (hm θ hθ).differentiableAt.hasDerivAt
  have hDA : HasDerivAt A (-φ * deriv ψ θ * m θ) θ := by
    have hs : HasDerivAt (fun s => q - ψ s) (-deriv ψ θ) θ := HasDerivAt.const_sub q hDψ
    have h := (HasDerivAt.const_mul φ hs).mul hDm
    have hh : φ * -deriv ψ θ * m θ + φ * (q - ψ θ) * deriv m θ =
        -φ * deriv ψ θ * m θ := by rw [hEq]; ring
    rw [hh] at h
    exact h
  have hDB : HasDerivAt B (-q) θ := by
    have hs : HasDerivAt (fun s : ℝ => φ-s) (-1) θ := HasDerivAt.const_sub φ (hasDerivAt_id θ)
    simpa only [mul_neg, mul_one] using HasDerivAt.const_mul q hs
  have hI : ∀ᶠ s in 𝓝 θ, s ∈ Ioi (0 : ℝ) := Ioi_mem_nhds hθ
  have hNear : B =ᶠ[𝓝 θ] A := hI.mono fun s hs => (hE hs).symm
  have hSlopes := (hDA.congr_of_eventuallyEq hNear).unique hDB
  apply (eq_div_iff (mul_pos hφ hψpos).ne').mpr
  linarith


set_option autoImplicit false

/-- The actual positive-discount infimum transform in the Chapter 9
source, including the removable root via differentiation rather than
division by zero. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F F' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q φ : ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X q e)
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F')
    (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = X t w)
    (hq : 0 < q) (hφ : 0 < φ) (hRoot : A.ψ φ = q)
    (hConv : ConvexOn ℝ (Ici 0) A.ψ) :
    let m := fun b : ℝ => ∫ p : Ω × E,
      Real.exp (b*pathInfAt X (e p.2) p.1) ∂P.prod ν
    (∀ b : ℝ, 0 < b → φ*(q-A.ψ b)*m b = q*(φ-b)) ∧
    (∀ b : ℝ, 0 < b → q = A.ψ b → 0 < deriv A.ψ b →
      m b = q / (φ*deriv A.ψ b)) := by
  intro m
  have hMomX (b : ℝ) (hb : 0 ≤ b) := A.laplace 1 b hb
  have hXd : Ioi (0 : ℝ) ⊆ interior (integrableExpSet (A.X 1) P) := by
    apply interior_maximal _ isOpen_Ioi
    intro b hb
    exact (hMomX b hb.le).1
  have hXan := analyticOnNhd_cgf.mono hXd
  have hψ_eq (b : ℝ) (hb : 0 ≤ b) : cgf (A.X 1) P b = A.ψ b := by
    unfold cgf mgf
    rw [(hMomX b hb).2, Real.log_exp, NNReal.coe_one, one_mul]
    rfl
  have hψ₀ : A.ψ 0 = 0 := by rw [← hψ_eq 0 le_rfl]; simp [cgf,mgf]
  have hψan : AnalyticOnNhd ℝ A.ψ (Ioi 0) :=
    hXan.congr isOpen_Ioi (fun b hb => hψ_eq b hb.le)
  let J := fun p : Ω × E => pathInfAt X (e p.2) p.1
  have hI := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P ν F X e q 1 hX he zero_lt_one hDomain
  have hJInt (b : ℝ) (hb : 0 ≤ b) : Integrable (fun p => Real.exp (b*J p)) (P.prod ν) :=
    (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp_aemeasurable (aemeasurable_const.mul hI.1)).aestronglyMeasurable
      (hI.2.mono fun _ hp => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb hp))
  have hJd : Ioi (0 : ℝ) ⊆ interior (integrableExpSet J (P.prod ν)) := by
    apply interior_maximal _ isOpen_Ioi
    intro b hb
    exact hJInt b hb.le
  have hmAn : AnalyticOnNhd ℝ m (Ioi 0) := analyticOnNhd_mgf.mono hJd
  have hLocal := Kyprianou.Ch09.McKean.sourceAvramInfimumWhBridge P ν F F' X e q φ
    hX he hDomain A hA hq hφ hRoot
  refine actualPositiveInfimumAnalyticContinuation A.ψ m q φ hq hφ hψan hmAn ?_
  intro b hb hbφ
  have hθ : 0 ≤ b/φ := div_nonneg hb.le hφ.le
  have hθ₁ : b/φ < 1 := (div_lt_one hφ).mpr hbφ
  have hB := hConv.2 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show φ ∈ Ici 0 from mem_Ici.mpr hφ.le)
    (sub_nonneg.mpr hθ₁.le) hθ (sub_add_cancel 1 (b/φ))
  change A.ψ ((1-b/φ)*0+(b/φ)*φ) ≤ (1-b/φ)*A.ψ 0+(b/φ)*A.ψ φ at hB
  rw [mul_zero,zero_add, div_mul_cancel₀ _ hφ.ne',hψ₀,hRoot,mul_zero,zero_add] at hB
  exact hLocal b hb.le hbφ (hB.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hθ₁ hq))
