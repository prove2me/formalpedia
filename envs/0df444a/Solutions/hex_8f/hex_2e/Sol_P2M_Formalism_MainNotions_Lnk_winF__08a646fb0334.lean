-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Lnk_winF__08a646fb0334
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:22.869028+00:00
-- url     : https://prove2.me/submissions/0bf25458-ed26-4ef9-ab97-131d6fea81de

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos
import Theorems.hex_4f.hex_ad.Thm_P2M_Formalism_MainNotions_Lnk_k_le_X__1fd36707f1a2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (sK : SizeK L) (hE1 : L.sc.x ^ (5 : ℝ) ≤ Real.exp (1 * L.sc.x ^ (L.sc.eps / 3))) :
    D.R.k * L.sc.b' ≤ L.sc.a := by
  obtain ⟨hx, hb, ha, hX, hb'⟩ := sc_pos L.sc
  have hk := k_le_X' sK hE1
  unfold Scale.b'
  calc (D.R.k : ℝ) * (L.sc.a / L.sc.X') = L.sc.a * ((D.R.k : ℝ) / L.sc.X') := by ring
    _ ≤ L.sc.a * 1 := mul_le_mul_of_nonneg_left ((div_le_one hX).2 hk) ha.le
    _ = L.sc.a := mul_one _
end Formalism.MainNotions.Lnk
