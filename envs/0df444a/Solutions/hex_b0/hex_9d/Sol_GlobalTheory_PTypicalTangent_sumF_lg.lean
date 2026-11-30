-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.sumF_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:19.217338+00:00
-- url     : https://prove2.me/submissions/b2c23074-9e38-4d78-89f3-b7410ca87efc

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_d0.hex_c6.Thm_GlobalTheory_PTypicalTangent_sumList_eq
import Theorems.hex_41.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptSumL_lg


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
theorem _root_.solution (G : LogFGL v d) {m : ℕ} (g : Fin m → Fin d → PowerSeries C)
    (h : ∀ j, PTGood v (g j)) (a : Fin d) :
    G.lgCurve (G.sumF g) a = ∑ j, G.lgCurve (g j) a := by
  show subst (G.sumF g) (G.lg a) = _
  rw [LogFGL.sumF, sumList_eq, ptSumL_lg G _ (fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact fun c => (h j c).1)]
  simp [List.map_ofFn, List.sum_ofFn, LogFGL.lgCurve]
end GlobalTheory.PTypicalTangent
