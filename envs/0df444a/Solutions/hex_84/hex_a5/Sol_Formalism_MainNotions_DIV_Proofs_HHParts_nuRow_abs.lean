-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.nuRow_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:49.592146+00:00
-- url     : https://prove2.me/submissions/31d535dc-0cc1-409b-b073-73210f747459

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_91.hex_50.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_Nj_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_c7.hex_e2.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_P_le_pow
import Theorems.hex_12.hex_61.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_srcPar_abs
import Theorems.hex_cf.hex_c0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_wSz_abs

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
theorem _root_.solution (P5 : ParameterChoice' D L) (hN : SizeN L) (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L)
    (hEta : SizeEta L) (hDel : SizeDel L) (w : D.what₂.Word) (j : ℕ) (hj : j ≤ D.R.m) (τ : D.what₂.Tau) (i : ℕ)
    (hi : i < D.R.N (j - 1)) : |Formalism.BasicNotions.DV.nuRow D w j τ i| ≤ 11 * szPol L ^ 5 * L.sc.b := by
  have h1 := srcPar_abs P5 hN hK hLa hBot hEta hDel w τ i
  have h2 := wSz_abs hN hK hLa hBot hEta j τ
  have hN1 := Nj_le L (j - 1) (by omega)
  have hN2 := Nj_le L j hj
  have hi' : (i : ℝ) < D.R.N (j - 1) := by exact_mod_cast hi
  have hb := one_le_b L
  have hP := one_le_szPol L
  have hP5 : szPol L ≤ szPol L ^ 5 * L.sc.b := by
    have := P_le_pow (L := L) (b := 5) (by norm_num)
    have : 0 ≤ szPol L ^ 5 := by positivity
    nlinarith
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  unfold Formalism.BasicNotions.DV.nuRow
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
end Formalism.MainNotions.DIV.Proofs.HHParts
