-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyMomentConvergenceFromExponents
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:41.936397+00:00
-- url     : https://prove2.me/submissions/f3bdbce6-db17-4a4b-af78-4b20da99b494

import Mathlib
import Theorems.hex_40.hex_08.Thm_RefractedLevy2010_Bridges_exponentialMomentLimitFromSquareBound

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ)
    (hm : ∀ n t,Measurable (F n t)) (hg : ∀ t,Measurable (G t))
    (hU : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G t ω) atTop (Iic T))
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ θ,0≤θ → Tendsto (fun n => f n θ) atTop (𝓝 (g θ)))
    (hE : ∀ n t θ,0≤θ → Integrable (fun ω => Real.exp (θ*F n t ω)) P ∧
      (∫ ω,Real.exp (θ*F n t ω) ∂P)=Real.exp ((t:ℝ)*f n θ)) :
    ∀ t θ,0≤θ → Integrable (fun ω => Real.exp (θ*G t ω)) P ∧
      (∫ ω,Real.exp (θ*G t ω) ∂P)=Real.exp ((t:ℝ)*g θ) := by
  intro t θ hθ
  let A₀ (n : ℕ) (ω : Ω) := Real.exp (θ*F n t ω)
  let A₁ (ω : Ω) := Real.exp (θ*G t ω)
  have hPt : ∀ᵐ ω ∂P,Tendsto (fun n => A₀ n ω) atTop (𝓝 (A₁ ω)) := by
    filter_upwards [hU] with ω hu
    exact Real.continuous_exp.continuousAt.tendsto.comp (((hu t).tendsto_at (mem_Iic.mpr le_rfl)).const_mul θ)
  have hEq (n : ℕ) (ω : Ω) : (A₀ n ω)^2=Real.exp ((2*θ)*F n t ω) := by
    rw [show (2:ℕ)=1+1 from rfl,pow_succ,pow_one]
    dsimp only [A₀]
    rw [← Real.exp_add]
    congr 1; ring
  have hθ2 : 0≤2*θ := by positivity
  have hM (n : ℕ) : ∫ ω,(A₀ n ω)^2 ∂P=Real.exp ((t:ℝ)*f n (2*θ)) := by
    simp_rw [hEq]
    exact (hE n t (2*θ) hθ2).2
  have hL : Tendsto (fun n => Real.exp ((t:ℝ)*f n (2*θ))) atTop (𝓝 (Real.exp ((t:ℝ)*g (2*θ)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp ((hf (2*θ) hθ2).const_mul (t:ℝ))
  let C := Real.exp ((t:ℝ)*g (2*θ))+1
  have hC : 0≤C := by dsimp only [C]; positivity
  have hK : ∀ᶠ n in atTop,(∫ ω,(A₀ n ω)^2 ∂P)≤C := by
    simp_rw [hM]
    exact ((tendsto_order.mp hL).2 C (by dsimp [C]; linarith)).mono fun _ h => h.le
  have H := RefractedLevy2010.Bridges.exponentialMomentLimitFromSquareBound P A₀ A₁
    (fun n => ((hm n t).const_mul θ).exp) ((hg t).const_mul θ).exp
    (fun _ _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _) hPt
    (fun n => by simp_rw [hEq]; exact (hE n t (2*θ) hθ2).1) C hC hK
  refine ⟨H.1,?_⟩
  have HU : Tendsto (fun n => ∫ ω,A₀ n ω ∂P) atTop (𝓝 (Real.exp ((t:ℝ)*g θ))) := by
    simp_rw [show ∀ n,(∫ ω,A₀ n ω ∂P)= Real.exp ((t:ℝ)*f n θ) from fun n => (hE n t θ hθ).2]
    exact Real.continuous_exp.continuousAt.tendsto.comp ((hf θ hθ).const_mul (t:ℝ))
  exact tendsto_nhds_unique H.2 HU
