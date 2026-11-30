-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.cv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:44:18.118213+00:00
-- url     : https://prove2.me/submissions/c3793184-3890-4982-b150-a8233a918ffd

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_ed.hex_40.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_cv_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution (S : Submodule L M) (g : PowerSeries L) (y : ℤ → M) (m : ℤ) (hy : ∀ k < m, y k = 0)
    (hS : ∀ k, y k ∈ S) (k : ℤ) : cv g y k ∈ S := by
  rw [cv_eq_sum g y m hy k (k - m + 1).toNat (by omega)]
  exact Submodule.sum_mem _ fun j _ => S.smul_mem _ (hS _)
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
