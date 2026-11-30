-- Prove2me | solution 1 for GlobalTheory.LogJacobian.subst_substSecondBlockZero_secondBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:59:14.004742+00:00
-- url     : https://prove2.me/submissions/53f38fc6-f5bd-4921-81cd-517e7895336d

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Theorems.hex_3d.hex_45.Thm_GlobalTheory_LogJacobian_hasSubst_substSecondBlockZero
import Theorems.hex_6b.hex_c7.Thm_GlobalTheory_LogJacobian_subst_zero_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.LogJacobian
noncomputable section
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.LogJacobian
theorem _root_.solution (G : LogFGL v d) (g : MvPowerSeries (Fin d) C) :
    subst (substSecondBlockZero (C := C) d) (subst (fun b => (X (Sum.inr b) : MvPowerSeries (Fin d ⊕ Fin d) C)) g)
      = MvPowerSeries.C (constantCoeff g) := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (fun b => constantCoeff_X _)) (hasSubst_substSecondBlockZero d)]
  have : (fun b : Fin d => subst (substSecondBlockZero (C := C) d) (X (Sum.inr b) : MvPowerSeries (Fin d ⊕ Fin d) C))
      = fun _ => 0 := by
    funext b; rw [subst_X (hasSubst_substSecondBlockZero d)]; rfl
  rw [this, subst_zero_eq]
end GlobalTheory.LogJacobian
