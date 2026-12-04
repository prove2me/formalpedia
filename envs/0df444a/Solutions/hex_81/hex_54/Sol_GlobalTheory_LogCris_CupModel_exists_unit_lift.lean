-- Prove2me | solution 1 for GlobalTheory.LogCris.CupModel.exists_unit_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:09:03.108441+00:00
-- url     : https://prove2.me/submissions/ac777d61-c0ab-41b8-90eb-bb89fa14d024

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
import Theorems.hex_23.hex_c5.Thm_GlobalTheory_LogCris_CupModel_isNilpotent_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
variable {b : Base} {L : b.Fun}
namespace GlobalTheory.LogCris.CupModel
theorem _root_.solution (T : Thick L) (v : (T.B ⧸ T.J)ˣ) :
    ∃ w : T.Bˣ, Units.map (Ideal.Quotient.mk T.J).toMonoidHom w = v := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (v : T.B ⧸ T.J)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : (T.B ⧸ T.J)ˣ).val
  have h1 : a * c - 1 ∈ T.J := by
    rw [← Ideal.Quotient.eq, map_mul, ha, hc, map_one, Units.mul_inv]
  have h2 : IsUnit (a * c) := by
    have := (isNilpotent_of_mem T h1).isUnit_add_one
    rwa [sub_add_cancel] at this
  exact ⟨(isUnit_of_mul_isUnit_left h2).unit, Units.ext ha⟩
end GlobalTheory.LogCris.CupModel
