-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.inV_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:43:52.030656+00:00
-- url     : https://prove2.me/submissions/56ed7852-fbde-4002-b625-3a4cefcbbcd8

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_be.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_subst_ps
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X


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
theorem _root_.solution (j : Fin 2) {f : PowerSeries C} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : ∀ n, V.Ge 0 (PowerSeries.coeff n f)) :
    MvPowerSeries.constantCoeff (inV j f) = 0 ∧ IntS V (inV j f) :=
  subst_ps (MvPowerSeries.constantCoeff_X j) (PartialDerivEval.intS_X j) hf0 hf
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
