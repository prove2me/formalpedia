-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_tor_mem_d0b49080fd71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:03:05.465524+00:00
-- url     : https://prove2.me/submissions/c135f3f5-4a63-40c6-83e6-079d9c9afe24

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Theorems.hex_9e.hex_94.Thm_P2M_Formalism_BasicNotions_Examples__NZ_alg_units_zpow_3344230cc488
import Theorems.hex_42.hex_f0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_natAct_tor_ec765600073e
import Theorems.hex_4e.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_EV_3b4c7e1ea6b1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v0 : Fin P.nV) (a0 : Fin (P.m + 1)) :
    ∃ u : Oˣ, (torM P v0 a0, u) ∈ Γsub P hp ∧
      P.natAct (torM P v0 a0) (EV P) = algebraMap O Kf ((u⁻¹ : Oˣ) : O) • EV P := by
  obtain ⟨c, ⟨N, rfl⟩, hc⟩ := natAct_tor P v0 a0
  have h2O : IsUnit (2 : O) := by
    have := (isUnit_two_W P v0).map (P.j v0); rwa [map_ofNat] at this
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (2 : Kf) ^ N * (2 : Kf)⁻¹ ^ (LamTot P (v0, a0)) = (2 : Kf) ^ M :=
    ⟨N - LamTot P (v0, a0), by rw [zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv, inv_pow]⟩
  refine ⟨h2O.unit ^ (-M), ?_, ?_⟩ <;>
  · have : P.natAct (torM P v0 a0) (EV P) = algebraMap O Kf ((((h2O.unit ^ (-M))⁻¹ : Oˣ)) : O) • EV P := by
      rw [hc, LinearMap.smul_apply, AlgHom.toLinearMap_apply, subst_Gtor_EV, smul_smul, hM, zpow_neg, inv_inv,
        alg_units_zpow, IsUnit.unit_spec, map_ofNat]
    first
    | exact ⟨0, by rw [this, zpow_zero, one_mul]⟩
    | exact this
end Formalism.BasicNotions.Examples₂.NZ
