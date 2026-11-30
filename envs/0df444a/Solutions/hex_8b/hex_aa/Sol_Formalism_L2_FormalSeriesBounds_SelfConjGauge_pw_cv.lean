-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.pw_cv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:44:27.289352+00:00
-- url     : https://prove2.me/submissions/9ecb67c4-2f96-4a58-8b04-4632fd4f2f8c

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_16.hex_ab.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_intS_of_ps
import Theorems.hex_b5.hex_65.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_ps_of_intS
import Theorems.hex_be.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_subst_ps
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_f1.hex_09.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pow
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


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
theorem _root_.solution {n : ℕ} (hn : 0 < n) {δ : κ → PowerSeries C} (hδ : IsCv V δ) : IsCv V (pw n δ) := by
  intro i
  have hX : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries C) ^ n) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hXi : IntS V ((PowerSeries.X : PowerSeries C) ^ n) :=
    PartialDerivEval.intS_pow (intS_of_ps fun m => by
      rw [PowerSeries.coeff_X]; split_ifs; exacts [VF.Ge.one, VF.Ge.zero 0]) n
  obtain ⟨h0, hI⟩ := subst_ps (τ := Unit) hX hXi (hδ i).1 (hδ i).2
  exact ⟨h0, ps_of_intS hI⟩
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
