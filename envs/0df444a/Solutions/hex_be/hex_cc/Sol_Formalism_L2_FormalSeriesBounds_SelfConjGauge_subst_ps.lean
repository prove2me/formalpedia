-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.subst_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:35:04.840123+00:00
-- url     : https://prove2.me/submissions/053a78ce-debd-48bf-8577-5642079c260a

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_16.hex_ab.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_intS_of_ps
import Theorems.hex_3b.hex_48.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero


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
theorem _root_.solution {τ : Type} {a : MvPowerSeries τ C} (ha : MvPowerSeries.constantCoeff a = 0)
    (hai : IntS V a) {f : PowerSeries C} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : ∀ n, V.Ge 0 (PowerSeries.coeff n f)) :
    MvPowerSeries.constantCoeff (PowerSeries.subst a f) = 0 ∧ IntS V (PowerSeries.subst a f) := by
  refine ⟨constantCoeff_subst_zero (σ := Unit) (fun _ => ha) hf0, ?_⟩
  exact PartialDerivEval.intS_subst (fun _ => ha) (fun _ => hai) (intS_of_ps hf)
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
