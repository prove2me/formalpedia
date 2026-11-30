-- Prove2me | solution 1 for Formalism.MainNotions.S.data_conditions_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:18.047407+00:00
-- url     : https://prove2.me/submissions/319236e1-3eb5-40c8-8c08-edb7704ccbb4

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_1b.hex_db.Thm_Formalism_MainNotions_S_data1
import Theorems.hex_b9.hex_87.Thm_Formalism_MainNotions_S_data2
import Theorems.hex_c8.hex_e6.Thm_Formalism_MainNotions_S_data8
import Theorems.hex_1d.hex_95.Thm_Formalism_MainNotions_S_data7
import Theorems.hex_3d.hex_f7.Thm_Formalism_MainNotions_S_data3
import Theorems.hex_44.hex_f2.Thm_Formalism_MainNotions_S_data4
import Theorems.hex_56.hex_7a.Thm_Formalism_MainNotions_S_data5
import Theorems.hex_1f.hex_19.Thm_Formalism_MainNotions_S_data6
import Theorems.hex_cc.hex_d7.Thm_Formalism_MainNotions_S_formal_degree_two_sided_bound
import Theorems.hex_cc.hex_cc.Thm_Formalism_MainNotions_S_T_mod
import Theorems.hex_d2.hex_8e.Thm_Formalism_MainNotions_S_ne_of_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions NumberField
namespace Formalism.MainNotions.S
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (C0 : ℝ) (h1 : 1 ≤ C0)
    (hW : ∀ u, C0⁻¹ ≤ (D.duS u : ℝ) * Formalism.MainNotions.GamOf L ^ 2 / D.what₂.Dstar ∧
      (D.duS u : ℝ) * Formalism.MainNotions.GamOf L ^ 2 / D.what₂.Dstar ≤ C0) (hA : ArithmeticConditionsOfDatum D) : StandingNumericalData D C0 :=
  ⟨data1 L, data2, data3 L P, data4 L P, data5 L P, data6 L P, data7, data8, fun u => ⟨hA.1 u, T_mod D u⟩,
    formal_degree_two_sided_bound L C0 h1 hW, hA.2.1, hA.2.2.1, hA.2.2.2,
    fun u => ne_of_mod (D.host.g_prime 0).two_le (D.host.g_prime 1).two_le (T_mod D u)⟩
end Formalism.MainNotions.S
