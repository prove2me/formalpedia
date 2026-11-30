-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.v_padicInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:43.138167+00:00
-- url     : https://prove2.me/submissions/0fa44d29-2217-4c32-942b-fe184b974250

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_6a.hex_d0.Thm_Formalism_MainNotions_CrystallineLiftingInputs_v_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7c.hex_ec.Thm_Formalism_MainNotions_RamifiedCoefficientChains_v_pow_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (LL : FinExt l)
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution (x : ℤ_[l]) (hx : x ≠ 0) :
    P.v LL (algebraMap ℤ_[l] ↥LL.1 x) = ((x.valuation : ℕ) : WithTop ℚ) := by
  conv_lhs => rw [PadicInt.unitCoeff_spec hx]
  rw [map_mul, AddValuation.map_mul, v_unit, zero_add, map_pow, map_natCast]
  exact Formalism.MainNotions.RamifiedCoefficientChains.v_pow_nat (P.v LL) (P.v_l LL) _
end Formalism.MainNotions.CrystallineLiftingInputs
