-- Prove2me | solution 1 for Formalism.ExponentWindows.E.partners_primitive_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:04:47.491764+00:00
-- url     : https://prove2.me/submissions/a0b56164-5230-4d99-923b-68a7b59f3d21

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_c5.hex_14.Thm_Formalism_ExponentWindows_E_partner_fourth_arc_form
import Theorems.hex_08.hex_99.Thm_Formalism_ExponentWindows_E_partner_fourth_first_form
import Theorems.hex_40.hex_d7.Thm_Formalism_ExponentWindows_E_partner_fourth_second_form
import Theorems.hex_40.hex_7b.Thm_Formalism_ExponentWindows_E_partner_lattice_exists
import Theorems.hex_78.hex_8e.Thm_Formalism_ExponentWindows_E_height_inverse_holds
import Theorems.hex_cf.hex_44.Thm_Formalism_ExponentWindows_E_base_ring_good_holds
import Theorems.hex_d6.hex_bf.Thm_Formalism_ExponentWindows_E_height_bound_holds
import Theorems.hex_38.hex_d0.Thm_Formalism_ExponentWindows_E_one_add_unit_pow_formula
import Theorems.hex_50.hex_18.Thm_Formalism_ExponentWindows_E_truncation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
namespace Formalism.ExponentWindows.E
theorem _root_.solution : PartnersPrim := by
  intro O _ _ _ ϖ B n _ V _ _ L c ell hh H r S j M g sig e hϖ hdvd hp h3 hE3 hE4 hj1 hj hM hsig hP
  obtain ⟨u₁, hu⟩ := one_add_unit_pow_formula O ϖ B hϖ hdvd hp h3 hE4
  refine ⟨partner_fourth_arc_form O B n V L c ell H hE3 hE4 (hP.p9 _) hP.invX,
    partner_fourth_first_form O B n V L c ell hh H r S g hP.p5h hP.hh_le hP.mem hP.unitsAt,
    partner_fourth_second_form O B n V L c ell hh H r S hP.p5h (fun s hs => by have := hP.hh_le s hs; omega)
      hP.mem hP.unitsAt,
    partner_lattice_exists O B n V L c ell H r S j M g sig e hj (base_ring_good_holds O B j M g hE3 hE4 hM)
      (truncation_holds O B j M g sig h3 hj1 hE3 hsig) hP.span (hP.p9 _)
      (height_bound_holds O B u₁ n M V L _ hp hu hP.p9) (height_inverse_holds O B u₁ n M V L _ r e hp hu hP.p9 hP.span)
      hP.invP hP.pa1b hP.flP hP.flSat⟩
end Formalism.ExponentWindows.E
