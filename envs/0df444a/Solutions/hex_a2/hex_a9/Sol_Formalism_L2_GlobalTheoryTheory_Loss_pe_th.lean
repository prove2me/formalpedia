-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pe_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:49.313387+00:00
-- url     : https://prove2.me/submissions/7fafd628-fe0e-4cdf-9fad-45bdbf999616

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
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
theorem _root_.solution : 0 ≤ 1 / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ∧
    1 / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.x⁻¹ := by
  have hx := scale_pos_alt L.sc
  have hk : (1 : ℝ) ≤ D.R.k := by
    have : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hA : L.sc.x ≤ L.sc.x ^ (Scale.A / 2) := by
    have : L.sc.x ^ (1 : ℝ) ≤ L.sc.x ^ (Scale.A / 2) := Lnk.rpow_mono' _ (by unfold Scale.A; norm_num)
    rwa [Real.rpow_one] at this
  constructor
  · positivity
  · rw [one_div]
    apply inv_anti₀ hx
    nlinarith
end Formalism.L2.GlobalTheoryTheory.Loss
