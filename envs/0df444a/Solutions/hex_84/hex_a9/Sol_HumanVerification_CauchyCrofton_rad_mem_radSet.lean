-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.rad_mem_radSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:58:19.578142+00:00
-- url     : https://prove2.me/submissions/6b9d52ea-0fdd-4288-a206-4ba6c6d89e2e

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_0a.hex_7e.Thm_HumanVerification_CauchyCrofton_radSet_nonempty
import Theorems.hex_d0.hex_90.Thm_HumanVerification_CauchyCrofton_bddAbove_radSet
import Theorems.hex_5c.hex_e8.Thm_HumanVerification_CauchyCrofton_isClosed_radSet

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ (K : Set Point2)) (θ : ℝ) :
    rad K θ ∈ radSet K θ :=
  (isClosed_radSet θ).csSup_mem (radSet_nonempty h0 θ) (bddAbove_radSet θ)
end HumanVerification.CauchyCrofton
