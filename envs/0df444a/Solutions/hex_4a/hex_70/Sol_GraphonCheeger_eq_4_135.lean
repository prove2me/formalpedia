-- Prove2me | solution 1 for GraphonCheeger.eq_4_135
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:55:09.137872+00:00
-- url     : https://prove2.me/submissions/ff4edb8e-2b90-4764-af90-90b1433a4983

import Definitions.hex_18.hex_0f.Def_GraphonCheeger_InWc
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace GraphonCheeger

/-- (4.135), Definition 4.28, p.48 (Janson, Lo, McDiarmid, Skeja, Skerman, *Graphon Colourings and Limits of Graph Partitions*,
arXiv:2610.38599 (held version, sha256 3d198813…)): for a graphon `W` on `(Ω, F, µ)`, `W ∈ W_c` iff
`m(W, 1_A) = ∫_A k_W dµ ≥ c µ(A)` for every measurable `A ⊆ Ω`.

**Formalization Note.** `c ∈ [0, 1]` is the range of Definition 4.28. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Ω → ℝ) (hW : IsGraphon W) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    InWc μ W c ↔
      ∀ A : Set Ω, MeasurableSet A → c * (μ A).toReal ≤ ∫ x in A, degFun μ W x ∂μ  := by
  have meas : Measurable (Function.uncurry W) := hW.1
  have dm : StronglyMeasurable (GraphonCheeger.degFun μ W) := by
    exact meas.stronglyMeasurable.integral_prod_right'
  have bnd : ∀ x, ‖GraphonCheeger.degFun μ W x‖ ≤ 1 := by
    intro x
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => W x y) (C := 1) (Filter.Eventually.of_forall (fun y => by
      have := hW.2.2 x y
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2))
    simpa [GraphonCheeger.degFun] using h
  have int : Integrable (GraphonCheeger.degFun μ W) μ :=
    Integrable.of_bound dm.aestronglyMeasurable 1 (Filter.Eventually.of_forall bnd)
  have cst : ∀ A : Set Ω, ∫ _x in A, c ∂μ = c * (μ A).toReal := by
    intro A
    rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  constructor
  · intro h A hA
    rw [← cst]
    exact setIntegral_mono_ae (integrable_const c).integrableOn int.integrableOn h
  · intro h
    show ∀ᵐ x ∂μ, c ≤ GraphonCheeger.degFun μ W x
    have : (fun _ => c) ≤ᵐ[μ] GraphonCheeger.degFun μ W := by
      refine ae_le_of_forall_setIntegral_le (integrable_const c) int (fun A hA _ => ?_)
      rw [cst]; exact h A hA
    exact this


end GraphonCheeger

