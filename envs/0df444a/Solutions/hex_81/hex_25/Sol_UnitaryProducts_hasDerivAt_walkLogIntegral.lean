-- Prove2me | solution 1 for UnitaryProducts.hasDerivAt_walkLogIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:37.341876+00:00
-- url     : https://prove2.me/submissions/d1643ad8-360c-4327-a1be-e3af95f7d575

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_51.hex_da.Thm_UnitaryProducts_hasDerivWithinAt_walkLogIntegrand
public import Theorems.hex_80.hex_1a.Thm_UnitaryProducts_continuousOn_walkLogResolvent
public import Theorems.hex_46.hex_e1.Thm_UnitaryProducts_hasDerivAt_integral_compact_rectangle
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts
theorem _root_.solution {V D : ℝ → 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hV : ContinuousOn V (Icc a b))
    (hD : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (D x) x)
    (hu : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (V x - 1))) :
    HasDerivAt (fun x ↦ walkLogIntegral (V x))
      (∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * D s * walkLogResolvent (V s) t) s := by
  have hZ := continuousOn_walkLogResolvent hV hu
  have hv : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hV.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hd' : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hD.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  apply hasDerivAt_integral_compact_rectangle
    (F := fun x t ↦ (V x - 1) * walkLogResolvent (V x) t)
    (F' := fun x t ↦ walkLogResolvent (V x) t * D x * walkLogResolvent (V x) t)
    hs ((hv.sub continuousOn_const).mul hZ)
    ((hZ.mul hd').mul hZ)
  intro x hx t ht
  exact (hasDerivWithinAt_walkLogIntegrand (S := Set.univ) (hd x hx).hasDerivWithinAt
    (hu x ⟨hx.1.le, hx.2.le⟩ t ht)).hasDerivAt (by simp)
end UnitaryProducts
