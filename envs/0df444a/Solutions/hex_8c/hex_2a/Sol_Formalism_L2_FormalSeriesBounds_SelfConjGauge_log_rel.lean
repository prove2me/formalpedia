-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.log_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:33:05.792194+00:00
-- url     : https://prove2.me/submissions/422e475e-6f5b-46f5-88e3-f58f379c68b8

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_5f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_subst_inV
import Theorems.hex_33.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_inV_sum
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c5.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_InL_rescale
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_4b.hex_00.Thm_Formalism_L2_FormalSeriesBounds_alongCv_repar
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
theorem _root_.solution (X : RawChart C d I κ) (j : Fin 2) {l n : ℕ} (hn : 0 < n) {ζ : C} {γ δ : κ → PowerSeries C}
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hN : NormRel X l n ζ γ δ) (i : κ) :
    MvPowerSeries.subst (fun i => inV j (pw n δ i)) (X.lg i) =
      ∑ k ∈ Finset.range l, MvPowerSeries.subst (fun i => inV j (rc (ζ ^ k) γ i)) (X.lg i) := by
  have hX : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries C) ^ n) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hpw0 : ∀ i, PowerSeries.constantCoeff (pw n δ i) = 0 := fun i =>
    constantCoeff_subst_zero (σ := Unit) (fun _ => hX) (hδ i)
  have hrc0 : ∀ (c : C) i, PowerSeries.constantCoeff (rc c γ i) = 0 := fun c i => by
    show PowerSeries.constantCoeff (PowerSeries.rescale c (γ i)) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ i]
  rw [subst_inV j hpw0]
  simp only [subst_inV j (hrc0 _)]
  rw [← inV_sum]
  congr 1
  rw [show alongCv (pw n δ) (X.lg i) = PowerSeries.subst ((PowerSeries.X : PowerSeries C) ^ n) (alongCv δ (X.lg i)) from
    alongCv_repar hδ hX (X.lg i), hN i]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : PowerSeries.constantCoeff ((ζ ^ k) • (PowerSeries.X : PowerSeries C)) = 0 := by simp
  show PowerSeries.rescale (ζ ^ k) (alongCv γ (X.lg i)) = alongCv (fun i => PowerSeries.rescale (ζ ^ k) (γ i)) (X.lg i)
  rw [PowerSeries.rescale_eq_subst]
  simp only [PowerSeries.rescale_eq_subst]
  rw [alongCv_repar hγ hc]
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
