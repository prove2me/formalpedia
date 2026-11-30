-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pow_four_lt_ceil_threshold_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:33.059651+00:00
-- url     : https://prove2.me/submissions/324cb9f8-8a62-4beb-9858-0f2fc97850a2

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_86.hex_7d.Thm_Formalism_MainNotions_Lnk_x_pow_four_le_k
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
theorem _root_.solution (sK : SizeK L) (h3 : 3 ≤ L.sc.x) : L.sc.x ^ 4 + 1 ≤ ((⌈L.sc.p0 D.R.k⌉₊ : ℕ) : ℝ) := by
  have hx := scale_pos_alt L.sc
  refine le_trans ?_ (Nat.le_ceil _)
  have hk := Lnk.x_pow_four_le_k sK
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hk
  have h4 : (1 : ℝ) ≤ L.sc.x ^ 4 := one_le_pow₀ L.sc.one_lt_alt.le
  have hA : (2 : ℝ) ≤ L.sc.x ^ Scale.A := by
    have : L.sc.x ^ (1 : ℝ) ≤ L.sc.x ^ Scale.A := Lnk.rpow_mono' _ (by unfold Scale.A; norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hk1 : (1 : ℝ) ≤ (D.R.k : ℝ) := le_trans h4 hk
  unfold Scale.p0
  have h5 : (D.R.k : ℝ) ≤ (D.R.k : ℝ) ^ 2 := by nlinarith
  have h6 : (D.R.k : ℝ) ^ 2 * 2 ≤ (D.R.k : ℝ) ^ 2 * L.sc.x ^ Scale.A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  linarith
end Formalism.L2.GlobalTheoryTheory.Loss
