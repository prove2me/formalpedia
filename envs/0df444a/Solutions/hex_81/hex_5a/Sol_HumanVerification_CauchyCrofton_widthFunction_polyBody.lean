-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.widthFunction_polyBody
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:33.779978+00:00
-- url     : https://prove2.me/submissions/76472531-7a6a-4046-973a-c9f7ddf72c7c

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_b2.hex_df.Thm_HumanVerification_CauchyCrofton_supportFunction_polyBody
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {u : Point2} (hu : u ≠ 0) {M N : ℝ}
    (hMle : ∀ j : ℤ, (inner ℝ (vtx K A j) u : ℝ) ≤ M) (hMex : ∃ j : ℤ, (inner ℝ (vtx K A j) u : ℝ) = M)
    (hNle : ∀ j : ℤ, N ≤ (inner ℝ (vtx K A j) u : ℝ)) (hNex : ∃ j : ℤ, (inner ℝ (vtx K A j) u : ℝ) = N) :
    NRR.Geometry.ConvexBody.widthFunction (polyBody K A h0) u = M - N := by
  rw [NRR.Geometry.ConvexBody.widthFunction_def,
    supportFunction_polyBody h0 hu hMle hMex,
    supportFunction_polyBody h0 (neg_ne_zero.2 hu) (C := -N)
      (fun j => by rw [inner_neg_right]; linarith [hNle j])
      (by obtain ⟨j, hj⟩ := hNex; exact ⟨j, by rw [inner_neg_right, hj]⟩)]
  ring
end HumanVerification.CauchyCrofton
