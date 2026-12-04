-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.neg_logb_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:00:09.962094+00:00
-- url     : https://prove2.me/submissions/0ae38580-2b3c-475b-9221-1706bbdc7681

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsLocalRing R] {C : Type} [NormedField C]
variable {φ : FractionRing R →+* C}
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) : -Real.logb p ‖(p : C)‖ = 1 := by
  rw [hn, Real.logb_inv, neg_neg, Real.logb_self_eq_one (by exact_mod_cast hp.one_lt)]
end GlobalTheory.PeriodFormCompare
