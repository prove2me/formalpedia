-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.exists_horizonIntegrand_of_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:08:56.211083+00:00
-- url     : https://prove2.me/submissions/5dd0b5d6-71f7-4cca-8aee-d2058e5f6ccf

import Definitions.hex_23.hex_fb.Def_LevyStochCalc_Brownian_ItoRange_F002
import Theorems.hex_9a.hex_a5.Thm_LevyStochCalc_Brownian_Ito_HorizonIntegrand_integral_mean_zero
import Theorems.hex_a7.hex_df.Thm_LevyStochCalc_Brownian_Ito_isClosed_itoRange
namespace LevyStochCalc.Brownian.Ito
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
namespace HorizonIntegrand
variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
end HorizonIntegrand
section Representation
variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
  (W : LevyStochCalc.Brownian.BrownianMotion P) (hℱ : IsBrownianFiltration W ℱ)
theorem _root_.solution (hT : 0 < T)
    (hsep : ∀ r : Ω → ℝ, MemLp r 2 P → AEStronglyMeasurable[ℱ T] r P →
      (∫ ω, r ω ∂P = 0) →
      (∀ G : HorizonIntegrand P ℱ T, ∫ ω, r ω * G.integral W hℱ ω ∂P = 0) → r =ᵐ[P] 0)
    {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P) (hZm : AEStronglyMeasurable[ℱ T] Z P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) :
    ∃ G : HorizonIntegrand P ℱ T, Z =ᵐ[P] G.integral W hℱ := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI hcl : IsClosed ((itoRange W hℱ hT : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) :=
    isClosed_itoRange W hℱ hT
  haveI : CompleteSpace (itoRange W hℱ hT) := hcl.completeSpace_coe
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    (itoRange W hℱ hT).exists_add_mem_mem_orthogonal (hZ2.toLp Z)
  obtain ⟨G₀, hG₀⟩ := hy
  have hsplit : Z =ᵐ[P] fun ω => G₀.integral W hℱ ω + (z : Ω → ℝ) ω := by
    filter_upwards [hZ2.coeFn_toLp, Lp.coeFn_add y z, hG₀] with ω e1 e2 e3
    rw [← e1, hyz, e2, Pi.add_apply, e3]
  have hzmem : MemLp (z : Ω → ℝ) 2 P := Lp.memLp z
  have hzmeas : AEStronglyMeasurable[ℱ T] (z : Ω → ℝ) P := by
    have hd : (z : Ω → ℝ) =ᵐ[P] fun ω => Z ω - G₀.integral W hℱ ω := by
      filter_upwards [hsplit] with ω e1
      rw [e1]; ring
    exact (hZm.sub (HorizonIntegrand.aestronglyMeasurable W hℱ G₀)).congr hd.symm
  have hymean : ∫ ω, G₀.integral W hℱ ω ∂P = 0 :=
    HorizonIntegrand.integral_mean_zero W hℱ hT.le G₀
  have hzint : Integrable (z : Ω → ℝ) P := hzmem.integrable (by norm_num)
  have hyint : Integrable (G₀.integral W hℱ) P :=
    (HorizonIntegrand.memLp W hℱ G₀).integrable (by norm_num)
  have hzmean : ∫ ω, (z : Ω → ℝ) ω ∂P = 0 := by
    have := integral_congr_ae (μ := P) hsplit
    rw [integral_add hyint hzint, hymean, zero_add] at this
    rw [← this, hZ0]
  have hzperp : ∀ G : HorizonIntegrand P ℱ T,
      ∫ ω, (z : Ω → ℝ) ω * G.integral W hℱ ω ∂P = 0 := by
    intro G
    have hmem : (HorizonIntegrand.memLp W hℱ G).toLp (G.integral W hℱ)
        ∈ itoRange W hℱ hT := ⟨G, MemLp.coeFn_toLp _⟩
    have hinner := (Submodule.mem_orthogonal _ z).mp hz _ hmem
    rw [L2.inner_def] at hinner
    have hcongr : ∫ ω, (((HorizonIntegrand.memLp W hℱ G).toLp (G.integral W hℱ) :
          Ω → ℝ) ω * (z : Ω → ℝ) ω) ∂P = ∫ ω, G.integral W hℱ ω * (z : Ω → ℝ) ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (HorizonIntegrand.memLp W hℱ G)] with ω e1
      rw [e1]
    have hrw : ∫ ω, G.integral W hℱ ω * (z : Ω → ℝ) ω ∂P = 0 := by
      rw [← hcongr, ← hinner]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp [RCLike.inner_apply, mul_comm])
    rw [← hrw]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  have hzzero := hsep (z : Ω → ℝ) hzmem hzmeas hzmean hzperp
  refine ⟨G₀, ?_⟩
  filter_upwards [hsplit, hzzero] with ω e1 e2
  rw [e1, e2]
  simp
end Representation
end LevyStochCalc.Brownian.Ito
