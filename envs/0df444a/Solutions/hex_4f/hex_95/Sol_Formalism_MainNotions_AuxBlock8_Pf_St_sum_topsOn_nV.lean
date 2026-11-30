-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.sum_topsOn_nV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:27:13.103472+00:00
-- url     : https://prove2.me/submissions/c7ba36cd-8dfe-432c-afff-ffb38047f6d0

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_bf.hex_fe.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_sum_topsOn
import Theorems.hex_64.hex_7c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_isV_phi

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
open Classical
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) {p : ℕ} (hc : IsResidueClassZero D p) {t0 : HH D} (h0 : X.bs (stepP D p) t0 = t0)
    (F : HH D → ℝ) : ∑ s ∈ (topsOn X p t0).filter (fun s => ¬ IsV X p s), F s =
      ∑ i ∈ (topsPos D p t0).filter (fun i => ¬ IsTypeV i), F (phi D p t0 i) := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_topsOn X hc h0]
  apply Finset.sum_congr rfl
  intro i _
  exact if_congr (not_congr (isV_phi X hc h0 i)) rfl rfl
end Formalism.MainNotions.AuxBlock8.Pf.St
