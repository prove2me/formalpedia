-- Prove2me | solution 1 for GlobalTheory.RankOneReduction.span_unit_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:45.90596+00:00
-- url     : https://prove2.me/submissions/4cbcf7d1-13a6-43b4-901a-5e89ff5cec8b

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {m : ℕ}
namespace GlobalTheory.RankOneReduction
theorem _root_.solution (u : (k⟦X⟧)ˣ) (p : ℕ) (x : Vc k m) :
    Submodule.span k⟦X⟧ {((u : k⟦X⟧) * PowerSeries.X ^ p) • x} = Submodule.span k⟦X⟧ {vv k ^ (p : ℤ) • x} := by
  rw [mul_smul, Submodule.span_singleton_smul_eq u.isUnit]
  congr 2
  change (((PowerSeries.X : k⟦X⟧) ^ p : k⟦X⟧) : k⸨X⸩) • x = _
  rw [PowerSeries.coe_pow, ← vv_eq_coe_X, zpow_natCast]
end GlobalTheory.RankOneReduction
