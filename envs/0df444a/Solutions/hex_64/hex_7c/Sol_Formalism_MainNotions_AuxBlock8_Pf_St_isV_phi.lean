-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.isV_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:22:24.367459+00:00
-- url     : https://prove2.me/submissions/4144d8d3-e22e-4a55-bec3-362237f08d34

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_cf.hex_26.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_partner_count_of_central
import Theorems.hex_13.hex_17.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_phi_inj
import Theorems.hex_f0.hex_20.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_bs_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) {p : ℕ} (hc : IsResidueClassZero D p) {t0 : HH D} (h0 : X.bs (stepP D p) t0 = t0)
    (i : Fin (addOrderOf (hP D p))) : IsV X p (phi D p t0 i) ↔ IsTypeV i := by
  unfold IsV IsTypeV
  rw [bs_phi X hc h0, partner_count_of_central hc]
  constructor
  · rintro ⟨i', hi', hev, hh⟩
    have : (⟨i', hi'⟩ : Fin (addOrderOf (hP D p))) = i := phi_inj p t0 hh
    rw [← this]
    exact hev
  · intro hev
    exact ⟨i, i.2, hev, rfl⟩
end Formalism.MainNotions.AuxBlock8.Pf.St
