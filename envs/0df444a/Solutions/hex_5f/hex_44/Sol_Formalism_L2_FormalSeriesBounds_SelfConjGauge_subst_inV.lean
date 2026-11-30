-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.subst_inV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:24:33.248143+00:00
-- url     : https://prove2.me/submissions/12acd776-d05c-4974-ba4c-6582355bed38

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjGauge
theorem _root_.solution (j : Fin 2) {x : κ → PowerSeries C} (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (F : MvPowerSeries κ C) :
    MvPowerSeries.subst (fun i => inV j (x i)) F = inV j (alongCv x F) := by
  unfold inV alongCv
  simp only [PowerSeries.subst]
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hx)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ : Unit => MvPowerSeries.constantCoeff_X j))]
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
