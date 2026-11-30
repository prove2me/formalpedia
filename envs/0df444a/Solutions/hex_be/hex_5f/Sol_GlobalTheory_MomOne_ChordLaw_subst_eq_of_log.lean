-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.subst_eq_of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:47.386371+00:00
-- url     : https://prove2.me/submissions/8606c65d-1be7-497b-aee4-10b06b899c80

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_13.hex_08.Thm_GlobalTheory_MomOne_ChordLaw_subst_psubst
import Theorems.hex_ff.hex_c1.Thm_GlobalTheory_MomOne_ChordLaw_psubst_psubst
import Theorems.hex_b1.hex_dd.Thm_GlobalTheory_MomOne_ChordLaw_hasSubst_two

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
theorem _root_.solution {U ℓ : PowerSeries k} (hℓ : PowerSeries.constantCoeff ℓ = 0)
    (hUℓ : PowerSeries.subst ℓ U = PowerSeries.X (R := k)) {F : MvPowerSeries (Fin 2) k}
    (hF : constantCoeff F = 0)
    (h : PowerSeries.subst F ℓ = PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) k) ℓ +
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) k) ℓ)
    {g₀ g₁ : MvPowerSeries σ k} (h₀ : constantCoeff g₀ = 0) (h₁ : constantCoeff g₁ = 0) :
    subst ![g₀, g₁] F = PowerSeries.subst (PowerSeries.subst g₀ ℓ + PowerSeries.subst g₁ ℓ) U := by
  have ha := hasSubst_two h₀ h₁
  have e : F = PowerSeries.subst (PowerSeries.subst F ℓ) U := by
    rw [← psubst_psubst hF hℓ, hUℓ, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hF)]
  have c0 : ∀ i, constantCoeff (PowerSeries.subst (X i : MvPowerSeries (Fin 2) k) ℓ) = 0 := fun i =>
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hℓ
  rw [e, h, subst_psubst ha (by simp [c0]), subst_add ha, subst_psubst ha (constantCoeff_X 0),
    subst_psubst ha (constantCoeff_X 1), subst_X ha, subst_X ha]
  rfl
end GlobalTheory.MomOne.ChordLaw
