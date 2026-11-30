-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.rank_count_scaled_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:34.43284+00:00
-- url     : https://prove2.me/submissions/ef2990ff-2a3c-4d87-af73-897d74d86878

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_6a.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_Loss_rpow_neg_two_eq_inv_sq_alt
import Theorems.hex_4b.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_absorb
import Theorems.hex_f1.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_m_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_ef.hex_72.Thm_Formalism_MainNotions_Lnk_n_le_x_cubed
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (sN : SizeN L) (sM : SizeM L) (sTT : SizeTT L) (h3 : 3 ≤ L.sc.x) :
    0 ≤ (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ) ∧
    (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ) ≤ (L.sc.x ^ 2)⁻¹ := by
  have hx := scale_pos_alt L.sc
  have hp : 0 ≤ L.sc.x ^ (-12 : ℝ) := Real.rpow_nonneg hx.le _
  refine ⟨by positivity, ?_⟩
  have hd1 : L.sc.delta1 ≤ 1 := by
    unfold Scale.delta1
    calc L.sc.x ^ (-(L.sc.eps / 8)) ≤ L.sc.x ^ (0 : ℝ) := Lnk.rpow_mono' _ (by linarith [L.sc.eps_pos])
      _ = 1 := Real.rpow_zero _
  have hn := Lnk.n_le_x_cubed sN
  have hn0 : (0 : ℝ) ≤ (D.R.n : ℝ) := Nat.cast_nonneg _
  have hT : (D.host.TT.card : ℝ) ≤ L.sc.x ^ (4 : ℝ) := by
    have h1 := sTT.2
    unfold szNst at h1
    have h2 : 2 * (D.R.n : ℝ) * L.sc.delta1 ≤ 2 * (D.R.n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hd1 (by positivity)
    have h4 := pe_absorb L.sc (c := 2) (by linarith) 3
    rw [show (3 : ℝ) + 1 = 4 by norm_num] at h4
    linarith
  have hmT : (D.R.m : ℝ) * (D.host.TT.card : ℝ) ≤ L.sc.x ^ (5 : ℝ) := by
    calc (D.R.m : ℝ) * (D.host.TT.card : ℝ) ≤ L.sc.x * L.sc.x ^ (4 : ℝ) :=
          mul_le_mul (pe_m_le sM) hT (Nat.cast_nonneg _) hx.le
      _ ≤ L.sc.x ^ ((4 : ℝ) + 1) := pe_absorb L.sc (le_refl _) _
      _ = L.sc.x ^ (5 : ℝ) := by norm_num
  rw [← rpow_neg_two_eq_inv_sq_alt]
  calc (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ) ≤ L.sc.x ^ (5 : ℝ) * L.sc.x ^ (-12 : ℝ) :=
        mul_le_mul_of_nonneg_right hmT hp
    _ = L.sc.x ^ (-7 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
    _ ≤ L.sc.x ^ (-2 : ℝ) := Lnk.rpow_mono' _ (by norm_num)
end Formalism.L2.GlobalTheoryTheory.Loss
