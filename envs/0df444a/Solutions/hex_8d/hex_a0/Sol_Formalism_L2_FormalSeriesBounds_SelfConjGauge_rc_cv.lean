-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.rc_cv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:44.871062+00:00
-- url     : https://prove2.me/submissions/ec74e721-cfb9-4d32-80cb-10c19b91e2c9

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_c5.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_InL_rescale
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow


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
theorem _root_.solution {c : C} (hc : V.Ge 0 c) {γ : κ → PowerSeries C} (hγ : IsCv V γ) : IsCv V (rc c γ) := by
  intro i
  refine ⟨?_, fun n => ?_⟩
  · show PowerSeries.constantCoeff (PowerSeries.rescale c (γ i)) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (hγ i).1]
  · show V.Ge 0 (PowerSeries.coeff n (PowerSeries.rescale c (γ i)))
    rw [PowerSeries.coeff_rescale]
    exact (hc.pow n).mul_int ((hγ i).2 n)
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
