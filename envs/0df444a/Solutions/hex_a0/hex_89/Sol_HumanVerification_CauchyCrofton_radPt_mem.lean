-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.radPt_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:06:11.945866+00:00
-- url     : https://prove2.me/submissions/df63e04f-9e8a-4d26-9348-9c4d334381fa

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_84.hex_a9.Thm_HumanVerification_CauchyCrofton_rad_mem_radSet

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ (K : Set Point2)) (θ : ℝ) :
    radPt K θ ∈ (K : Set Point2) := (rad_mem_radSet h0 θ).2
end HumanVerification.CauchyCrofton
