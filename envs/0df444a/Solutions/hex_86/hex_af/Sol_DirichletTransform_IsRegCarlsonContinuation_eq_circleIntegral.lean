-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonContinuation.eq_circleIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:23:47.058131+00:00
-- url     : https://prove2.me/submissions/f658629d-afc9-4c95-b0ca-3bc098a128b6

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Theorems.hex_f4.hex_f4.Thm_DirichletTransform_isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonContinuation
theorem _root_.solution {n : ℕ}
    {f : ℂ → ℂ} {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation (iteratedDeriv n f) z G)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hz : Set.range z ⊆ ball c R) (b : ι → ℂ) :
    G b = (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ s in C(c, R), continuedRegCarlsonResolvent n b z s * f s :=
  congrFun (hG.eq
    (isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation n hR hf hz)) b
end IsRegCarlsonContinuation
end DirichletTransform
