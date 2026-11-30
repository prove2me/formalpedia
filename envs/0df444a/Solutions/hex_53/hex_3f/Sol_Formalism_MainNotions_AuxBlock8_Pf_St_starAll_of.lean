-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.starAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:47:55.921075+00:00
-- url     : https://prove2.me/submissions/076732ed-8412-485b-8b22-19b496f77975

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_ce.hex_72.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_starAt_D
import Theorems.hex_0d.hex_ce.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_starAt_E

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
theorem _root_.solution (X : Inst D L) {K : Consts} (hK : K.Nonneg) (P : ParameterChoice' D L) {C31 C bo : ℝ}
    (A1 : adm1 D L X C31) (hC31 : 0 < C31) (Nn : NumStar D L K C31 C bo) : StarAll X K C bo := by
  intro a b hW p hcand t0 ht0 j hj
  rcases lt_or_ge (p : ℝ) (L.sc.p0 D.R.k) with h0 | h0
  · exact starAt_D X hK P A1 hC31 Nn hW hcand h0 ht0 hj
  · exact starAt_E X hK P A1 hC31 Nn hW hcand h0 ht0 hj
end Formalism.MainNotions.AuxBlock8.Pf.St
