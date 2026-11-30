-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.bT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:05:15.518941+00:00
-- url     : https://prove2.me/submissions/d1f7612c-9c3d-4a21-ae87-00e283745c41

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_54.hex_16.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_x_pos
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_f3.hex_70.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_le
import Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__nonneg_dfe184f8f012
import Theorems.hex_d2.hex_0f.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__le_a_62edb3220a0a
import Theorems.hex_4c.hex_a8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_eq
import Theorems.hex_59.hex_e8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_one
import Theorems.hex_c4.hex_0e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_delta1_le
import Theorems.hex_ec.hex_ca.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_LaG_le
import Theorems.hex_55.hex_84.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_LaG_pos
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
theorem _root_.solution (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L) (t : D.host.TT) :
    (L.bT t : ℝ) ≤ 2 * szPol L ^ 5 * L.sc.b := by
  have hP := one_le_szPol L
  have hb := one_le_b L
  have hk := k_one hK
  have hNs : szNst L ≤ szPol L := by
    unfold szNst; refine le_trans ?_ (f_le L); rw [f_eq]
    have := delta1_le (L := L); have h0 : (0:ℝ) ≤ D.R.n := Nat.cast_nonneg _
    nlinarith
  have hNs0 : 0 ≤ szNst L := by
    unfold szNst; have : 0 ≤ L.sc.delta1 := (Real.rpow_pos_of_pos (sc_x_pos L) _).le
    positivity
  have hxe : L.sc.x ^ L.sc.eps ≤ szPol L := L_le L
  have hxe0 : 0 ≤ L.sc.x ^ L.sc.eps := (sc_L_pos L).le
  have hG : L.LaG ≤ szPol L ^ 2 := (LaG_le hLa).trans (pow_le_pow_left₀ (sc_L_pos L).le (L_le L) 2)
  have hG0 := (LaG_pos hLa).le
  have hb' : L.sc.b' ≤ szPol L * L.sc.b := (b'_le_a L).trans (a_le L hK)
  have hb'0 := b'_nonneg L
  have e1 : szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' ≤ szPol L * szPol L * szPol L ^ 2 * (szPol L * L.sc.b) := by
    apply mul_le_mul _ hb' hb'0 (by positivity)
    apply mul_le_mul _ hG hG0 (by positivity)
    exact mul_le_mul hNs hxe hxe0 (by positivity)
  have e2 : szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k ≤ szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' :=
    div_le_self (by positivity) hk
  have := hBot t
  have h5 : szPol L * L.sc.b ≤ szPol L ^ 5 * L.sc.b := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    calc szPol L = szPol L ^ 1 := (pow_one _).symm
      _ ≤ szPol L ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have h6 : szPol L * szPol L * szPol L ^ 2 * (szPol L * L.sc.b) = szPol L ^ 5 * L.sc.b := by ring
  linarith
end Formalism.MainNotions.DIV.Proofs.HHParts
