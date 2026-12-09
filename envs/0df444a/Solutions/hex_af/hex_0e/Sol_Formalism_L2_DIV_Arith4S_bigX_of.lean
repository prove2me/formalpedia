-- Prove2me | solution 1 for Formalism.L2.DIV.Arith4S.bigX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:38:02.261626+00:00
-- url     : https://prove2.me/submissions/f56d4f33-7e8f-4b03-9f87-80f33013a085

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_b6.hex_21.Thm_Formalism_G0_TopsCount_a_nonneg
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_d7.hex_54.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_N_le
import Theorems.hex_53.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_nonneg
import Theorems.hex_63.hex_ca.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_eta_le
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_59.hex_e8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_one
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_a7.hex_b3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_n_pos
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_9f.hex_92.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_t_le
import Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_94.hex_3c.Thm_Formalism_MainNotions_WeightDegreeSizes_eta_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_64.hex_91.Thm_GZeroLogBound
import Theorems.hex_dd.hex_00.Thm_P2M_Formalism_BasicNotions_Scale_one_le_X__e65f810b33e9
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
import Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__nonneg_dfe184f8f012
import Theorems.hex_2e.hex_9f.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_X__ec2de9612251
import Theorems.hex_f4.hex_9d.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___le_9b8f2bfec4c6
import Theorems.hex_b7.hex_a2.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___nonneg_db5b8358a1b4
import Theorems.hex_7b.hex_81.Thm_P2M_Formalism_MainNotions_G_w___le_0707b865fb6d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.MainNotions.DIV.Proofs.HHParts (one_le_szPol f_le k_le m_le t_le N_le L_le one_le_b a_nonneg b'_nonneg one_le_X' n_pos
  k_one w''_nonneg w''_le eta_le)
variable {D : D7} (L : SizeData₂ D)
variable {L}
variable (L) (Del h0 : ℕ)
namespace Formalism.L2.DIV.Arith4S
theorem _root_.solution (hx16 : 16 ≤ L.sc.x)
    (hx : (48 * (max L.Ct 5 + 3) / L.sc.eps + 6 / L.sc.eps + 2) ^ (6 / L.sc.eps) ≤ L.sc.x) : BigX L := by
  refine ⟨hx16, ?_⟩
  have heps := L.sc.eps_pos
  set c := 48 * (max L.Ct 5 + 3) / L.sc.eps + 6 / L.sc.eps + 2 with hc
  have hc0 : 0 ≤ c := by
    have := le_max_right L.Ct 5
    have : 0 ≤ 48 * (max L.Ct 5 + 3) / L.sc.eps := div_nonneg (by linarith) heps.le
    have : 0 ≤ 6 / L.sc.eps := by positivity
    linarith
  have h1 : (c ^ (6 / L.sc.eps)) ^ (L.sc.eps / 6) ≤ L.sc.x ^ (L.sc.eps / 6) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hc0 _) hx (by positivity)
  have h2 : (c ^ (6 / L.sc.eps)) ^ (L.sc.eps / 6) = c := by
    rw [← Real.rpow_mul hc0, show 6 / L.sc.eps * (L.sc.eps / 6) = 1 by field_simp, Real.rpow_one]
  linarith
end Formalism.L2.DIV.Arith4S
