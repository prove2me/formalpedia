-- Prove2me | solution 1 for UnitaryProducts.walkLogHessian_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:34.44159+00:00
-- url     : https://prove2.me/submissions/d7cc8aff-0c52-48d1-9395-f5c69a5abd0f

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_48.hex_c7.Thm_UnitaryProducts_cfc_unit_chord
public import Theorems.hex_03.hex_7f.Thm_UnitaryProducts_chord_ne_zero_of_slitPlane
public import Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
public import Theorems.hex_41.hex_e2.Thm_UnitaryProducts_isStarNormal_evol_one
public import Theorems.hex_a7.hex_84.Thm_UnitaryProducts_walkLogIntegral_evol
public import Theorems.hex_81.hex_25.Thm_UnitaryProducts_hasDerivAt_walkLogIntegral
public import Theorems.hex_5a.hex_1c.Thm_UnitaryProducts_hasDerivAt_walkLogDerivativeIntegral

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open Filter
open scoped Topology
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H Hd V Vd Vdd : ℝ → 𝕄} {Hdd : 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b)
    (hH : ∀ x ∈ Icc a b, (H x).IsHermitian)
    (hwindow : ∀ x ∈ Icc a b, ‖H x‖ < π)
    (he : ∀ x ∈ Icc a b, evol (H x) 1 = V x)
    (hHd : ∀ x ∈ Ioo a b, HasDerivAt H (Hd x) x)
    (hHdd : HasDerivAt Hd Hdd s)
    (hV : ContinuousOn V (Icc a b))
    (hVd : ContinuousOn Vd (Icc a b))
    (hVdd : ContinuousOn Vdd (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (Vd x) x)
    (hdd : ∀ x ∈ Ioo a b, HasDerivAt Vd (Vdd x) x) :
    (-I) • Hdd =
      ∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * Vdd s * walkLogResolvent (V s) t -
          (2 * t) • (walkLogResolvent (V s) t * Vd s * walkLogResolvent (V s) t *
            Vd s * walkLogResolvent (V s) t) := by
  have hnormal (x : ℝ) (hx : x ∈ Icc a b) : IsStarNormal (V x) := by
    rw [← he x hx]; exact isStarNormal_evol_one (hH x hx)
  have hspec (x : ℝ) (hx : x ∈ Icc a b) : spectrum ℂ (V x) ⊆ Complex.slitPlane := by
    rw [← he x hx]
    exact spectrum_evol_one_subset_slitPlane (hH x hx) (hwindow x hx)
  have hu : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
      IsUnit (1 + t • (V x - 1)) := by
    intro x hx t ht
    letI := hnormal x hx
    rw [← cfc_unit_chord (V x) t]
    exact isUnit_cfc (p := IsStarNormal) (fun z : ℂ ↦ 1 + t • (z - 1)) (V x)
      (by fun_prop) (hnormal x hx) fun z hz ↦ chord_ne_zero_of_slitPlane (hspec x hx hz) ht
  have hI (x : ℝ) (hx : x ∈ Icc a b) : walkLogIntegral (V x) = (-I) • H x := by
    rw [← he x hx]
    exact walkLogIntegral_evol (hH x hx) (hwindow x hx)
  have hJ (x : ℝ) (hx : x ∈ Ioo a b) :
      (∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V x) t * Vd x * walkLogResolvent (V x) t) = (-I) • Hd x := by
    have hder := hasDerivAt_walkLogIntegral hx hV hVd hd hu
    have heq : (fun y ↦ (-I) • H y) =ᶠ[𝓝 x] (fun y ↦ walkLogIntegral (V y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hI y ⟨hy.1.le, hy.2.le⟩).symm
    exact (hder.congr_of_eventuallyEq heq).unique ((hHd x hx).const_smul (-I))
  have hder := hasDerivAt_walkLogDerivativeIntegral hs hV hVd hVdd hd hdd hu
  have heq : (fun x ↦ (-I) • Hd x) =ᶠ[𝓝 s]
      (fun x ↦ ∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V x) t * Vd x * walkLogResolvent (V x) t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact (hJ x hx).symm
  exact ((hder.congr_of_eventuallyEq heq).unique (hHdd.const_smul (-I))).symm
end UnitaryProducts
