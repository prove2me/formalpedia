-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.size_window_at_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:22:46.321172+00:00
-- url     : https://prove2.me/submissions/93a6221a-2048-448d-953f-5ac84b5b05fe

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_Lnk_winA
import Theorems.hex_6c.hex_e3.Thm_Formalism_MainNotions_Lnk_winL
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB
import Theorems.hex_ec.hex_5e.Thm_Formalism_MainNotions_Lnk_winC
import Theorems.hex_dd.hex_cf.Thm_Formalism_MainNotions_Lnk_winM
import Theorems.hex_74.hex_d2.Thm_Formalism_MainNotions_Lnk_winH
import Theorems.hex_1c.hex_a2.Thm_Formalism_MainNotions_Lnk_winO
import Theorems.hex_03.hex_f9.Thm_Formalism_MainNotions_Lnk_winI
import Theorems.hex_4f.hex_ad.Thm_P2M_Formalism_MainNotions_Lnk_k_le_X__1fd36707f1a2
import Theorems.hex_3c.hex_aa.Thm_P2M_Formalism_MainNotions_Lnk_X__le_a_de49b93f6dc3
import Theorems.hex_8f.hex_2e.Thm_P2M_Formalism_MainNotions_Lnk_winF__08a646fb0334
import Theorems.hex_7a.hex_a2.Thm_Formalism_MainNotions_Lnk_winG
import Theorems.hex_dc.hex_ea.Thm_Formalism_MainNotions_Lnk_winJ
import Theorems.hex_34.hex_26.Thm_Formalism_MainNotions_Lnk_winK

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
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (P : ParameterChoice' D L) (sN : SizeN L) (sM : SizeM L) (sK : SizeK L)
    (hLa : 0 ≤ L.La ∧ L.La ≤ 2 * L.sc.x ^ L.sc.eps) (hv : 0 < D.host.v) (hw1 : 1 ≤ L.sc.w'' D.R.n)
    (hN : L.sc.x ^ (-L.sc.eps) ≤ (D.host.T2.card : ℝ) / D.R.n) (c6 : ℝ) (hX : XL L.sc c6) : Win_at L 5 c6 := by
  obtain ⟨h3, hE1, hE3, hE4, -, -⟩ := hX
  exact ⟨winA sM, winB sM sK, winC sK, (k_le_X' sK hE1).trans (X'_le_a _), hLa.1, hLa.2, winF' sK hE1,
    winG hw1, winH L, winI P, winJ sN c6 h3 hE3, winK P sN sK h3 hE4, winL sM, winM P, hN, winO L, hv⟩
end Formalism.MainNotions.Lnk
