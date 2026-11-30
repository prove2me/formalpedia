-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.le_rad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:58:08.126106+00:00
-- url     : https://prove2.me/submissions/e5c84a42-f88c-4e54-a307-95af9c4fdb76

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_d0.hex_90.Thm_HumanVerification_CauchyCrofton_bddAbove_radSet

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {t : ℝ} {θ : ℝ} (ht : 0 ≤ t) (htK : t • circleVec θ ∈ (K : Set Point2)) :
    t ≤ rad K θ := le_csSup (bddAbove_radSet θ) ⟨ht, htK⟩
end HumanVerification.CauchyCrofton
