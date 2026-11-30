-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.nsmul_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:04.189802+00:00
-- url     : https://prove2.me/submissions/60fb7885-5d8e-4d0b-a62c-43c193a2db94

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_6e.hex_f3.Thm_GlobalTheory_PTypicalTangent_nsmul_good
import Theorems.hex_f5.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptAdd_lg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution (G : LogFGL v d) {ga : Fin d → PowerSeries C} (h : PTGood v ga) :
    ∀ n a, G.lgCurve (G.nsmulF n ga) a = (n : C) • G.lgCurve ga a
  | 0, a => by
    show subst (0 : Fin d → PowerSeries C) (G.lg a) = ((0 : ℕ) : C) • subst ga (G.lg a)
    rw [subst_zero_of_constantCoeff_zero (G.lg_const a), Nat.cast_zero, zero_smul]
  | n + 1, a => by
    show subst (ptAdd G ga (G.nsmulF n ga)) (G.lg a) = ((n + 1 : ℕ) : C) • subst ga (G.lg a)
    rw [ptAdd_lg G (fun b => (h b).1) (fun b => (nsmul_good G h n b).1)]
    show subst ga (G.lg a) + G.lgCurve (G.nsmulF n ga) a = _
    rw [solution G h n a, Nat.cast_succ, add_smul, one_smul, add_comm]
    rfl
end GlobalTheory.PTypicalTangent
