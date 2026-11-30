-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_physical_step_witness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:16:42.865975+00:00
-- url     : https://prove2.me/submissions/1433b7fc-4a60-4eb6-8134-bbbe90157189

import Mathlib
import Theorems.hex_03.hex_d0.Thm_AvramDividend_Classical_avram_locmoll_band_step_witness_three
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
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
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    ∀ ω, ∃ a b c : ℕ → ℝ → ℝ,
      (∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n)) ∧
      (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = Real.exp (-(q * (r : ℝ))))) := by 
  dsimp only
  intro ω
  let v : ℕ → ℕ → ℝ≥0 := fun n i => min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
  let A : ℕ → ℕ → ℝ := fun n i => x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω
  let B : ℕ → ℕ → ℝ := fun n i =>
    let r := v n (i+1)
    if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
  let E : ℕ → ℕ → ℝ := fun n i => Real.exp (-(q * (v n (i+1) : ℝ)))
  obtain ⟨a,b,c,hmf,h0,hcell⟩ := avram_locmoll_band_step_witness_three
    (fun n i => (v n i : ℝ)) (fun n => m n + 1) (θ ω : ℝ)
    (avram_locmoll_band_clipped_grid_unique T.toNNReal (θ ω) (hθle ω) m)
    x (x - rightLimit D 0 ω) 1 A B E
  refine ⟨a,b,c,hmf,?_⟩
  intro n t ht
  refine ⟨?_,?_⟩
  · intro hz
    subst t
    exact h0 n
  · intro hp
    obtain ⟨i,hi,hv,ha,hb,hc⟩ := hcell n t ⟨hp,ht.2⟩
    exact ⟨i,Finset.mem_range.mp hi,hv.1,hv.2,ha,hb,hc⟩
