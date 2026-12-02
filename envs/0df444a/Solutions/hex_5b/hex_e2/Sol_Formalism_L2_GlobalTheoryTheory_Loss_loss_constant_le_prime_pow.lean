-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.loss_constant_le_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:47.837588+00:00
-- url     : https://prove2.me/submissions/01fafd79-0e21-4aed-8f70-376813a9b6f7

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a5.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_prime
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (tie : ParTie P L K C bo Cr) :
    ∀ p ∈ PsAt L, p < P.p₀ → P.K₀ ≤ (p : ℝ) ^ ((ldAt X K C bo).L₁ p - 1) := by
  intro p hp _
  have hpp := pd_prime hp
  have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have hk : (0 : ℝ) < (D.R.k : ℝ) := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 0 < D.R.k)
  have hy : 0 < (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A) := mul_pos (pow_pos hk 2) (Real.rpow_pos_of_pos hx _)
  show P.K₀ ≤ (p : ℝ) ^ ((leastPowerExponent L p : ℝ) - 1)
  rw [tie.K₀]
  unfold leastPowerExponent
  push_cast
  rw [add_sub_cancel_right]
  calc (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A)
      = (p : ℝ) ^ Real.logb p ((D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A)) :=
        (Real.rpow_logb (by linarith) h1p.ne' hy).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1p.le (Nat.le_ceil _)
end Formalism.L2.GlobalTheoryTheory.Loss
