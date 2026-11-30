-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_physical_step_cost_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:44:54.209345+00:00
-- url     : https://prove2.me/submissions/11b0a90c-bad5-4276-9a00-939270a76319

import Mathlib
import Theorems.hex_d2.hex_02.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_finite
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
import Theorems.hex_37.hex_de.Thm_AvramDividend_Classical_avram_locmoll_band_step_integral_with_initial
import Theorems.hex_3f.hex_5b.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_initial_mass
import Theorems.hex_47.hex_9c.Thm_AvramDividend_Classical_avram_locmoll_band_secant_cell_mass
import Theorems.hex_19.hex_d8.Thm_AvramDividend_Classical_avram_locmoll_band_cell_cost_exact
import Theorems.hex_d5.hex_ee.Thm_AvramDividend_Classical_avram_locmoll_band_clock_le_ruin
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let Cost : ℕ → ℝ := fun n =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
      let B' : ℝ≥0 → ℝ := fun r =>
        if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
        then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
      (g x - g (x - rightLimit D 0 ω)) +
        ∑ i ∈ Finset.range (k n), if v i < v (i+1) then E (v (i+1) : ℝ) *
          (g (Z i) - g (B' (v (i+1)))) else 0
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = E (r : ℝ))) →
    ∀ n, (∫ t, c n t * Q (a n t) (b n t) ∂μ) = Cost n := by 
  classical
  dsimp only
  intro hcell n
  let S := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  let μ := (dividendMeasure D ω).restrict S
  let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
  let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
  let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
  let B : ℝ≥0 → ℝ := fun r =>
    if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
    then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
  let f : ℕ → ℝ := fun i => Real.exp (-(q * (v (i+1) : ℝ))) * Q (Z i) (B (v (i+1)))
  haveI : IsFiniteMeasure μ := avram_locmoll_band_eligible_measure_finite X x q D hD.1.1 ω (θ ω)
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  obtain ⟨hmono,_,_⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal m
  have hv : Monotone v := fun i j hij => min_le_min (hmono n hij) le_rfl
  have hpos := avram_locmoll_band_clipped_grid_unique T.toNNReal (θ ω) (hθle ω) m n
  have hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 (θ ω : ℝ) :=
    (ae_restrict_mem hS).mono (fun t ht => ⟨ht.1.1,ht.2⟩)
  obtain ⟨ha0,hb0,hc0⟩ := (hcell n 0 ⟨⟨le_rfl,Or.inl rfl⟩,(θ ω).2⟩).1 rfl
  let F : ℝ → ℝ := fun t => c n t * Q (a n t) (b n t)
  have hF0 : F 0 = Q x (x - rightLimit D 0 ω) := by simp [F,ha0,hb0,hc0]
  have hF : ∀ i ∈ Finset.range (m n+1), ∀ᵐ t ∂μ,
      t ∈ Ioc (v i : ℝ) (v (i+1) : ℝ) → F t = f i := by
    intro i hi
    filter_upwards [ae_restrict_mem hS] with t ht hvi
    have hp : 0 < t := lt_of_le_of_lt (v i).2 hvi.1
    obtain ⟨j,hj,hjv,hju⟩ := hpos t ⟨hp,ht.2⟩
    obtain ⟨l,hl,hll,hlr,ha,hb,hc⟩ := (hcell n t ht).2 hp
    have hil : i = l := (hju i hi hvi).trans (hju l (Finset.mem_range.mpr hl) ⟨hll,hlr⟩).symm
    subst l
    simp only [F,ha,hb,hc,f,Z,B,v]
  have heq := avram_locmoll_band_step_integral_with_initial μ
    (fun i => (v i : ℝ)) (m n+1) (θ ω : ℝ)
    (fun i j hij => NNReal.coe_le_coe.mpr (hv hij))
    (by simp [v]) hsupp hpos F _ f hF0 hF
  rw [heq,avram_locmoll_band_eligible_initial_mass X x D hD.1.1 ω (θ ω)]
  have hinit := avram_locmoll_band_secant_cell_mass g x (x - rightLimit D 0 ω)
  change Q x (x - rightLimit D 0 ω) * (x - (x - rightLimit D 0 ω)) = _ at hinit
  rw [show x - (x - rightLimit D 0 ω) = rightLimit D 0 ω by ring] at hinit
  rw [mul_comm (rightLimit D 0 ω),hinit]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact avram_locmoll_band_cell_cost_exact X x q D hD.1.1 ω (θ ω) g
    (v i) (v (i+1)) (hv (Nat.le_succ i)) (min_le_right _ _)
    (avram_locmoll_band_clock_le_ruin X x D hD.1.1 δ R hδ θ hprefix ω)
