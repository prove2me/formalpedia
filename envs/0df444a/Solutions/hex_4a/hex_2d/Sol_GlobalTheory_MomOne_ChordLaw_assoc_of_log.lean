-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.assoc_of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:12:07.289112+00:00
-- url     : https://prove2.me/submissions/9deac2c4-aa11-4abd-b0a0-1d11e8aa311b

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_ff.hex_c1.Thm_GlobalTheory_MomOne_ChordLaw_psubst_psubst
import Theorems.hex_be.hex_5f.Thm_GlobalTheory_MomOne_ChordLaw_subst_eq_of_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open MvPowerSeries
variable {k : Type} [CommRing k] {σ τ : Type}
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution {U ℓ : PowerSeries k} (hU : PowerSeries.constantCoeff U = 0)
    (hℓ : PowerSeries.constantCoeff ℓ = 0)
    (hUℓ : PowerSeries.subst ℓ U = PowerSeries.X (R := k))
    (hℓU : PowerSeries.subst U ℓ = PowerSeries.X (R := k)) {F : MvPowerSeries (Fin 2) k}
    (hF : constantCoeff F = 0)
    (h : PowerSeries.subst F ℓ = PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) k) ℓ +
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) k) ℓ) :
    subst ![subst ![(X 0 : MvPowerSeries (Fin 3) k), X 1] F, X 2] F =
      subst ![(X 0 : MvPowerSeries (Fin 3) k), subst ![(X 1 : MvPowerSeries (Fin 3) k), X 2] F] F := by
  have c0 : ∀ i, constantCoeff (PowerSeries.subst (X i : MvPowerSeries (Fin 3) k) ℓ) = 0 := fun i =>
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hℓ
  have key : ∀ i j : Fin 3, constantCoeff (subst ![(X i : MvPowerSeries (Fin 3) k), X j] F) = 0 ∧
      PowerSeries.subst (subst ![(X i : MvPowerSeries (Fin 3) k), X j] F) ℓ =
        PowerSeries.subst (X i : MvPowerSeries (Fin 3) k) ℓ +
          PowerSeries.subst (X j : MvPowerSeries (Fin 3) k) ℓ := by
    intro i j
    have hz : constantCoeff (PowerSeries.subst (X i : MvPowerSeries (Fin 3) k) ℓ +
          PowerSeries.subst (X j : MvPowerSeries (Fin 3) k) ℓ) = 0 := by simp [c0]
    rw [subst_eq_of_log hℓ hUℓ hF h (constantCoeff_X i) (constantCoeff_X j)]
    refine ⟨PowerSeries.constantCoeff_subst_eq_zero hz _ hU, ?_⟩
    rw [← psubst_psubst hz hU, hℓU, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hz)]
  rw [subst_eq_of_log hℓ hUℓ hF h (key 0 1).1 (constantCoeff_X 2),
    subst_eq_of_log hℓ hUℓ hF h (constantCoeff_X 0) (key 1 2).1, (key 0 1).2, (key 1 2).2, add_assoc]
end GlobalTheory.MomOne.ChordLaw
