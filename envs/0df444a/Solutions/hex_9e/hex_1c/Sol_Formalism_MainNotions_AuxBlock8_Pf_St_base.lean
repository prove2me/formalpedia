-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:26.855933+00:00
-- url     : https://prove2.me/submissions/cead32b9-dee1-47a2-a8ce-3df095ff872e

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_a1.hex_ee.Thm_Formalism_MainNotions_AuxBlock8_Pf_Nm_le_Sc
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586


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
theorem _root_.solution (P : ParameterChoice' D L) : 500 ≤ L.sc.w'' D.R.n ∧ cG L ≤ L.sc.w'' D.R.n ∧ L.sc.w'' D.R.n ≤ L.sc.b' ∧
    0 ≤ cG L ∧ L.Sc ≤ cG L := by
  obtain ⟨hk, hN, hSc⟩ := Nm_le_Sc P
  have hkS := P.kS_le
  obtain ⟨hw1, hw2⟩ := w''_le L.sc D.R.n D.R.ord_pos
  have hkSc : 5 * L.Sc ≤ (D.R.k : ℝ) * L.Sc := mul_le_mul_of_nonneg_right hk (by linarith)
  unfold cG
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
end Formalism.MainNotions.AuxBlock8.Pf.St
