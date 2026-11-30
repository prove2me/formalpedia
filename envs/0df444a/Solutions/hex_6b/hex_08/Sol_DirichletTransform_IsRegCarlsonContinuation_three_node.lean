-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonContinuation.three_node
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:25.293503+00:00
-- url     : https://prove2.me/submissions/2e5e1215-78b1-4d4a-8f4b-f9a443b5e1b0

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Theorems.hex_24.hex_9a.Thm_DirichletTransform_IsRegCarlsonContinuation_tangent_sub
public import Theorems.hex_ad.hex_d7.Thm_DirichletTransform_exists_isRegCarlsonContinuation


set_option autoImplicit true
@[expose] public section
open Complex Set MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonContinuation
theorem _root_.solution
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {z : ι → ℂ} (hz : range z ⊆ Ω) {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation f z G) (hΩopen : IsOpen Ω)
    (b : ι → ℂ) (i j k : ι) :
    (z i - z j) * G (b - Pi.single k 1) +
      (z j - z k) * G (b - Pi.single i 1) +
      (z k - z i) * G (b - Pi.single j 1) = 0 := by
  obtain ⟨D, hD⟩ := exists_isRegCarlsonContinuation hΩopen hΩconv hf.deriv hz
  have hij := hG.tangent_sub hΩconv hf hz hD b i j
  have hjk := hG.tangent_sub hΩconv hf hz hD b j k
  linear_combination (z j - z k) * hij - (z i - z j) * hjk
end IsRegCarlsonContinuation
end DirichletTransform
