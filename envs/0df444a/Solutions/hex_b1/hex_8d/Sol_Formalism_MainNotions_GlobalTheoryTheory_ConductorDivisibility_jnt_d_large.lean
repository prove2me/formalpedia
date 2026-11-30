-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.jnt_d_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:30:39.500722+00:00
-- url     : https://prove2.me/submissions/5ea77c90-9e68-47bc-a247-81f63ce1447d

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_c3.hex_70.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_sumLamChi_eq_zero_of_le_one
import Theorems.hex_c5.hex_97.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_G_eq_of_le_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
open MeasureTheory Set Filter Topology
namespace Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
theorem _root_.solution {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {a w1 w2 : ℝ} (ha : 0 < a)
    (h1 : a ≤ w1) (h12 : w1 ≤ w2) :
    ‖(w2 : ℂ) * gChi χ (a / w2) - (w1 : ℂ) * gChi χ (a / w1)‖ ≤ 3 * a * Real.log (w2 / w1) := by
  have hw1 : 0 < w1 := lt_of_lt_of_le ha h1
  have hw2 : 0 < w2 := lt_of_lt_of_le hw1 h12
  have hy1 : a / w1 ≤ 1 := (div_le_one hw1).mpr h1
  have hy2 : a / w2 ≤ 1 := (div_le_one hw2).mpr (h1.trans h12)
  have hlog : 0 ≤ Real.log (w2 / w1) := Real.log_nonneg ((one_le_div hw1).mpr h12)
  by_cases hχ : χ = 1
  · unfold gChi
    rw [if_pos hχ, if_pos hχ]
    have er : w2 * G (a / w2) - w1 * G (a / w1) = a * Real.log (w2 / w1) := by
      rw [G_eq_of_le_one hy1, G_eq_of_le_one hy2, Real.log_div ha.ne' hw1.ne', Real.log_div ha.ne' hw2.ne',
        Real.log_div hw2.ne' hw1.ne']
      field_simp
      ring
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, er, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hlog)]
    nlinarith [mul_nonneg ha.le hlog]
  · unfold gChi
    rw [if_neg hχ, if_neg hχ, sumLamChi_eq_zero_of_le_one χ hy1, sumLamChi_eq_zero_of_le_one χ hy2]
    have e0 : (w2 : ℂ) * (0 + ((a / w2 : ℝ) : ℂ) * logDerivativeAtOne χ) -
        (w1 : ℂ) * (0 + ((a / w1 : ℝ) : ℂ) * logDerivativeAtOne χ) = 0 := by
      have c1 : (w1 : ℂ) ≠ 0 := by exact_mod_cast hw1.ne'
      have c2 : (w2 : ℂ) ≠ 0 := by exact_mod_cast hw2.ne'
      push_cast
      field_simp
      ring
    rw [e0, norm_zero]
    exact mul_nonneg (by linarith) hlog
end Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
