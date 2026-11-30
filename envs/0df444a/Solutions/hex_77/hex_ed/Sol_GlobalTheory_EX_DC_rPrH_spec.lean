-- Prove2me | solution 1 for GlobalTheory.EX.DC.rPrH_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:56:26.903342+00:00
-- url     : https://prove2.me/submissions/6cdde44c-ff96-4f87-b549-1d5091645046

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
import Theorems.hex_6d.hex_65.Thm_GlobalTheory_EX_DC_cond_pos
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_EX_DC_absNorm_ccK_ne_zero
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt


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
theorem _root_.solution : (rPrH H).Prime ∧
    ¬ rPrH H ∣ H.QS * H.q * H.d * (H.pde - 1) * (H.pde' - 1) * Ideal.absNorm H.ccK := by
  refine Nat.sInf_mem (s := {p : ℕ | p.Prime ∧
    ¬ p ∣ H.QS * H.q * H.d * (H.pde - 1) * (H.pde' - 1) * Ideal.absNorm H.ccK}) ?_
  have h1 := cond_pos H
  have h2 : 0 < H.pde - 1 := Nat.sub_pos_of_lt H.pde_prime.one_lt
  have h3 : 0 < H.pde' - 1 := Nat.sub_pos_of_lt H.pde'_prime.one_lt
  have h4 := Nat.pos_of_ne_zero (absNorm_ccK_ne_zero H)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes
    (H.QS * H.q * H.d * (H.pde - 1) * (H.pde' - 1) * Ideal.absNorm H.ccK + 1)
  exact ⟨p, hpp, Nat.not_dvd_of_pos_of_lt (by positivity) hp⟩
end GlobalTheory.EX.DC
