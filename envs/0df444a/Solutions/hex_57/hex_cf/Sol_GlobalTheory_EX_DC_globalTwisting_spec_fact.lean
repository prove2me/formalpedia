-- Prove2me | solution 1 for GlobalTheory.EX.DC.globalTwisting_spec_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:39:33.633191+00:00
-- url     : https://prove2.me/submissions/97c6b958-5e95-46a0-ae85-33188500424a

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_EX_DC_absNorm_ccK_ne_zero
import Theorems.hex_09.hex_fc.Thm_GlobalTheory_EX_DC_one_lt_rPrH_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DC
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.EX.DC
theorem _root_.solution : (q0H H).Prime ∧ q0H H % (rPrH H * (H.QS * H.q * H.d)) = 1 ∧ ¬ q0H H ∣ Ideal.absNorm H.ccK := by
  refine Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ p % (rPrH H * (H.QS * H.q * H.d)) = 1 ∧ ¬ p ∣ Ideal.absNorm H.ccK}) ?_
  have h1 := one_lt_rPrH_mul H
  obtain ⟨p, hp, hlt, hm⟩ := Nat.exists_prime_gt_modEq_one (k := rPrH H * (H.QS * H.q * H.d)) (Ideal.absNorm H.ccK) (by omega)
  exact ⟨p, hp, Eq.trans hm (Nat.mod_eq_of_lt h1),
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (absNorm_ccK_ne_zero H)) hlt⟩
end GlobalTheory.EX.DC
