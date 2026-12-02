-- Prove2me | solution 1 for DeGiorgi.isHomogeneousWeakSolution_isSupersolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:51:53.120555+00:00
-- url     : https://prove2.me/submissions/62c47bad-714e-4d5e-b214-3619806e3d60

import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {A : EllipticCoeff d Ω} {u : E → ℝ}
    (h : IsHomogeneousWeakSolution A u) :
    IsSupersolution A u := by
  refine ⟨h.1, ?_⟩
  intro hu φ hφ hφw hφ_nonneg
  have hEq : bilinFormOfCoeff A hu hφw = 0 := h.2 hu φ hφ hφw
  simp [hEq]
end DeGiorgi
