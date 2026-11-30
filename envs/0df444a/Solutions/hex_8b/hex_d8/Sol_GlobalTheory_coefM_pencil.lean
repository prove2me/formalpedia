-- Prove2me | solution 1 for GlobalTheory.coefM_pencil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:18:41.771713+00:00
-- url     : https://prove2.me/submissions/2743f3de-71c1-45e3-94bd-a194bfbbc61e

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_24.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PencilOptionEquivLeftRenameSome
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMPencil
import Theorems.hex_d3.hex_a9.Thm_GlobalTheory_pencil_det_adjugate_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.PsCo.Cw2a.T_coefM_pencil := by
  intro n L I _ _ A0 B0
  have h := pencil_det_adjugate_coeff (τ := Fin L ⊕ EntIdx n) A0 B0
  simpa only [coefM, muM, inM, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Polynomial.lcoeff_apply, AlgEquiv.toLinearMap_apply, AlgHom.coe_coe] using h
end GlobalTheory
