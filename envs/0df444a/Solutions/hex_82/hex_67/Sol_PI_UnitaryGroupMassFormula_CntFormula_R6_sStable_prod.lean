-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.sStable_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:28:37.895443+00:00
-- url     : https://prove2.me/submissions/da498605-db22-4e8c-8211-c4700e327f68

import Mathlib
import Definitions.hex_68.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsExactIdeal
import Definitions.hex_39.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LinearIndependentOfDetGram
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero
import Definitions.hex_53.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordsUnique
import Theorems.hex_78.hex_18.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_mul
import Theorems.hex_88.hex_b5.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_one
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} (s : Finset ι)
    (𝔞 : ι → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (h : ∀ i, SStable (𝔞 i)) : SStable (∏ i ∈ s, 𝔞 i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact sStable_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact sStable_mul (h j) ih
end PI.UnitaryGroupMassFormula.CntFormula.R6
