-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.exists_formalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:59:28.537208+00:00
-- url     : https://prove2.me/submissions/6ae9c490-86c1-49f5-8890-fd11214d13bf

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_MomOne_ChordLaw_map_eqn
import Theorems.hex_99.hex_ff.Thm_GlobalTheory_MomOne_ChordLaw_map_fu
import Theorems.hex_1f.hex_1a.Thm_GlobalTheory_MomOne_ChordLaw_cc_fu
import Theorems.hex_32.hex_ec.Thm_GlobalTheory_MomOne_ChordLaw_exists_law
import Theorems.hex_ff.hex_c1.Thm_GlobalTheory_MomOne_ChordLaw_psubst_psubst
import Theorems.hex_be.hex_5f.Thm_GlobalTheory_MomOne_ChordLaw_subst_eq_of_log
import Theorems.hex_4a.hex_2d.Thm_GlobalTheory_MomOne_ChordLaw_assoc_of_log
import Theorems.hex_c3.hex_4f.Thm_GlobalTheory_MomOne_ChordLaw_log_law
import Theorems.hex_e4.hex_63.Thm_GlobalTheory_FormalCalc_pderiv_map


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
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution {R k : Type} [CommRing R] [IsDomain R] [Field k] [CharZero k] (φ : R →+* k)
    (hφ : Function.Injective φ) (W : WeierstrassCurve R) {U V : PowerSeries k} {c : k} (hc : c ≠ 0)
    (hU : PowerSeries.constantCoeff U = 0) (hV : PowerSeries.constantCoeff V = 0)
    (he : eqn ((W.map φ).map PowerSeries.C) U V = 0)
    (hd : PowerSeries.derivative k U = PowerSeries.C c * fu ((W.map φ).map PowerSeries.C) U V) :
    ∃ F : FormalGroup R,
      subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) k) U,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) k) U] (map φ F.toPowerSeries) =
      PowerSeries.subst (X 0 + X 1 : MvPowerSeries (Fin 2) k) U := by
  obtain ⟨F, G, w, hF, hG, hFG, hw⟩ := exists_law W
  have h1 : IsUnit (PowerSeries.coeff 1 U) := by
    have := congrArg PowerSeries.constantCoeff hd
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative] at this
    simp [fu, hU, hV] at this
    rw [this]
    exact hc.isUnit
  set ℓ := U.substInvOfIsUnit h1
  have hℓ : PowerSeries.constantCoeff ℓ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit U h1
  have hUℓ : PowerSeries.subst ℓ U = PowerSeries.X (R := k) :=
    PowerSeries.subst_substInvOfIsUnit_right U hU h1
  have hℓU : PowerSeries.subst U ℓ = PowerSeries.X (R := k) :=
    PowerSeries.subst_substInvOfIsUnit_left U hU h1
  have hup : (up (Fin 2) W).map (map φ) = up (Fin 2) (W.map φ) := by
    simp only [WeierstrassCurve.map_map]
    congr 1
    ext1 r
    simp
  have hF' : constantCoeff (map φ F) = 0 := by rw [constantCoeff_map, hF, map_zero]
  have hlog := log_law (W := W.map φ) hV hℓ hUℓ he hd (F := map φ F) (G := map φ G)
    (w := fun i => map φ (w i)) hF' (by rw [constantCoeff_map, hG, map_zero])
    (by rw [← hup, ← map_eqn, hFG, map_zero]) (fun i => by
      obtain ⟨a1, a2, a3⟩ := hw i
      refine ⟨by rw [constantCoeff_map, a1, map_zero], ?_, ?_⟩
      · rw [← hup, ← map_X φ, ← map_eqn, a2, map_zero]
      · rw [← hup, ← map_X φ, ← map_fu, ← map_fu, GlobalTheory.FormalCalc.pderiv_map, ← map_mul, a3])
  have hlin : ∀ i, coeff (Finsupp.single i 1) F = 1 := by
    intro i
    obtain ⟨a1, -, a3⟩ := hw i
    have := congrArg constantCoeff a3
    rw [map_mul, cc_fu (constantCoeff_X i) a1, cc_fu hF hG, one_mul,
      ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] at this
    simpa using this
  have hinj : Function.Injective (map φ : MvPowerSeries (Fin 3) R → MvPowerSeries (Fin 3) k) := by
    intro a b h
    ext d
    apply hφ
    simpa using congrArg (coeff d) h
  refine ⟨⟨F, hF, hlin 0, hlin 1, hinj ?_⟩, ?_⟩
  · have e (g₁ g₂ : MvPowerSeries (Fin 3) R) :
        (fun i => (![g₁, g₂] i).map φ) = ![g₁.map φ, g₂.map φ] := by
      ext1 i; fin_cases i <;> simp
    rw [map_subst (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hF),
      map_subst (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hF), e, e,
      map_subst HasSubst.X_X, map_subst HasSubst.X_X, e, e]
    simp only [map_X]
    exact assoc_of_log hU hℓ hUℓ hℓU hF' hlog
  · have c0 : ∀ i, constantCoeff (PowerSeries.subst (X i : MvPowerSeries (Fin 2) k) U) = 0 := fun i =>
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hU
    have c1 : ∀ i, PowerSeries.subst (PowerSeries.subst (X i : MvPowerSeries (Fin 2) k) U) ℓ =
        (X i : MvPowerSeries (Fin 2) k) := fun i => by
      rw [← psubst_psubst (constantCoeff_X i) hU, hℓU,
        PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_X i))]
    rw [subst_eq_of_log hℓ hUℓ hF' hlog (c0 0) (c0 1), c1, c1]
end GlobalTheory.MomOne.ChordLaw
