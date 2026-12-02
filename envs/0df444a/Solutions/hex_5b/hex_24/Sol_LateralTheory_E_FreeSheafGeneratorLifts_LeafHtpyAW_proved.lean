-- Prove2me | solution 1 for LateralTheory.E.FreeSheafGeneratorLifts.LeafHtpyAW_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:42:30.697633+00:00
-- url     : https://prove2.me/submissions/54a4775a-31ec-46b6-8562-b898298b4270

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
import Theorems.hex_d8.hex_c6.Thm_LateralTheory_E_LeafHtpyAWPf_LeafHAWExists_of
import Theorems.hex_c4.hex_6a.Thm_LateralTheory_E_FreeSheafGeneratorLifts_LeafHAWBounds_proved

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts
namespace LateralTheory.E.FreeSheafGeneratorLifts
theorem _root_.solution : LateralTheory.E.LeafTwPairUniquePf.LeafHtpyAW := by
  intro R _ I J K μ μ' ⟨h, hnat, hht⟩ E n m k hk α β γ γ' h₁ h₂
  obtain ⟨η, hη⟩ := LeafHAWExists_of R h hnat E hk α.1 β.1
  have hc := LeafHAWBounds_proved R μ μ' h hht E hk α β γ γ' h₁ h₂ η hη
  rw [← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
  exact ⟨k - 1, by omega, η, by rw [hc]; rfl⟩
end LateralTheory.E.FreeSheafGeneratorLifts
