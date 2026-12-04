-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__exampleHost_split_prime_split_ffb305dcd0a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:23:08.033703+00:00
-- url     : https://prove2.me/submissions/d5fe6b38-a024-409c-b8a6-e8242cec7a4a

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_cc.hex_3e.Def_P2M_Def_Formalism_LocalRingCardinality_SpanPowerMembership_SizeData__1ded82bdf0d2e4dc
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Theorems.hex_0b.hex_2c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_h_injective_ac6f7ae456b6
import Theorems.hex_3a.hex_51.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_inj_178e4da66502


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution : (placesOver H0.E H0.pde).ncard = Module.finrank ℚ H0.E ∧
    (placesOver H0.E H0.pde').ncard = Module.finrank ℚ H0.E :=
  ⟨placesOver_ncard_of_split_inj H0 exampleRanks_h_injective 751 (hp := ⟨by norm_num⟩)
      (by show ¬ (751 : ℕ) ∣ 2 ^ (2 + 2) * 571 * 599; norm_num) (by show jacobiSym (-571) 751 = 1; norm_num)
      (by show jacobiSym (-599) 751 = 1; norm_num)
      (Or.inr (by show ((751 : ℕ) : ZMod 16) = -1; decide +kernel)),
    placesOver_ncard_of_split_inj H0 exampleRanks_h_injective 991 (hp := ⟨by norm_num⟩)
      (by show ¬ (991 : ℕ) ∣ 2 ^ (2 + 2) * 571 * 599; norm_num) (by show jacobiSym (-571) 991 = 1; norm_num)
      (by show jacobiSym (-599) 991 = 1; norm_num)
      (Or.inr (by show ((991 : ℕ) : ZMod 16) = -1; decide +kernel))⟩
end Formalism.BasicNotions.Examples₂
