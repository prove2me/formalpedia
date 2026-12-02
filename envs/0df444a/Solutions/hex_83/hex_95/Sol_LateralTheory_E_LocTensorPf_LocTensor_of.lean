-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.LocTensor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:41:59.389558+00:00
-- url     : https://prove2.me/submissions/aabdacdb-39d7-4a16-8aa2-2f5b380e3ee4

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
import Theorems.hex_bd.hex_87.Thm_LateralTheory_E_LocTensorPf_isLocalRing_of_maximal_over_and_power_in_range
import Theorems.hex_24.hex_83.Thm_LateralTheory_E_LocTensorPf_maxOver
import Theorems.hex_e9.hex_07.Thm_LateralTheory_E_LocTensorPf_nontriv
import Theorems.hex_44.hex_4c.Thm_LateralTheory_E_LocTensorPf_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution : LateralTheory.E.SHTensorPf.LocTensor := by
  intro A X B Z x b u v hp hA hX hx hb hB
  obtain ⟨hAh, hAs⟩ := hA
  obtain ⟨hXh, _⟩ := hX
  have := nontriv x b u v hp hx hb
  exact isLocalRing_of_maximal_over_and_power_in_range Z X B u.hom v.hom (fun M hM => maxOver x b u v hp hx hb M hM) (frob x b u v hp hx hb)
end LateralTheory.E.LocTensorPf
