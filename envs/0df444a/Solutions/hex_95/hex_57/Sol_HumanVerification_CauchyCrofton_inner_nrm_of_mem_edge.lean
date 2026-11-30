-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.inner_nrm_of_mem_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:18.366091+00:00
-- url     : https://prove2.me/submissions/dbc03cfb-b31c-4f53-83c6-1100f15bb395

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {j : ℤ} {x : Point2} (hx : x ∈ edge K A j) :
    (inner ℝ x (nrm K A j) : ℝ) = dd K A j := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_vtx_nrm_left, inner_vtx_nrm_right, ← add_mul, hab, one_mul]
end HumanVerification.CauchyCrofton
