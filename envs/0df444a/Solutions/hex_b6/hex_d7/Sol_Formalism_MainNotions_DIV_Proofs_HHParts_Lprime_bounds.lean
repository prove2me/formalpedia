-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.Lprime_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:17:25.112452+00:00
-- url     : https://prove2.me/submissions/f7702909-9cb7-4651-99d6-2842dbadedbf

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_95.hex_d3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_nV_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_59.hex_e8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_one
import Theorems.hex_6b.hex_b3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_xth_le
import Theorems.hex_c1.hex_ae.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_log_rdE_bounds
import Theorems.hex_c7.hex_e2.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_P_le_pow
import Theorems.hex_e3.hex_7b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_nV_one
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hQD : SizeQD L) (hG : SizeG L) :
    0 ≤ Formalism.BasicNotions.DV.Lprime D L ∧ Formalism.BasicNotions.DV.Lprime D L ≤ 6 * szPol L ^ 2 := by
  obtain ⟨r0, r1⟩ := log_rdE_bounds hN hQD
  have hr : 1 ≤ D.host.rdE := hQD.2.2.2.2.2.2.1
  have hb := one_le_b L
  have hk := k_one hK
  have hv := nV_one hK
  have hkb : 1 ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
  have hg : ∀ i : Fin 2, 1 ≤ (D.host.g i : ℝ) ∧ Real.log (D.host.g i : ℝ) ≤ szPol L ^ 2 := by
    intro i
    obtain ⟨g1, -, g3⟩ := hG i i
    have : 1 ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := one_le_pow₀ hkb
    refine ⟨by linarith, g3.trans ?_⟩
    have := xth_le (L := L)
    have h0 := (sc_L_pos L).le
    have hL := L_le L
    calc L.sc.x ^ szTh L * L.sc.L ≤ L.sc.L * L.sc.L := mul_le_mul_of_nonneg_right this h0
      _ ≤ szPol L * szPol L := mul_le_mul hL hL h0 (by linarith [one_le_szPol L])
      _ = szPol L ^ 2 := (sq _).symm
  obtain ⟨g0a, g0b⟩ := hg 0
  obtain ⟨g1a, g1b⟩ := hg 1
  unfold Formalism.BasicNotions.DV.Lprime
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have lb : Real.log L.sc.b = L.sc.L := by unfold Scale.b; exact Real.log_exp _
  rw [lb]
  have l0 := Real.log_nonneg g0a; have l1 := Real.log_nonneg g1a; have lv := Real.log_nonneg hv
  have lv2 : Real.log (D.R.nV : ℝ) ≤ szPol L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith [nV_le L])
  have := (sc_L_pos L).le; have := L_le L
  have hP := one_le_szPol L
  have hP2 : szPol L ≤ szPol L ^ 2 := P_le_pow (by norm_num)
  constructor <;> nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts
