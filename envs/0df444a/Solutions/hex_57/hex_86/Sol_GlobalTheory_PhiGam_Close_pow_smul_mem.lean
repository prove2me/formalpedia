-- Prove2me | solution 1 for GlobalTheory.PhiGam.Close.pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:00:01.440418+00:00
-- url     : https://prove2.me/submissions/cf08b72d-8936-445c-8ffe-bebacb9b9012

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries in
variable {k : Type} [Field k] in
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] in
private lemma laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma (n : ℕ) :
    _root_.GlobalTheory.PhiGam.vv k ^ n = HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ n) := by
  rw [_root_.GlobalTheory.PhiGam.vv_eq_coe_X, map_pow]
end GlobalTheory.PhiGam.Close
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
omit [Module k V]
namespace GlobalTheory.PhiGam.Close
namespace _root_.GlobalTheory.PhiGam.Close
theorem _root_.solution {N : Submodule k⟦X⟧ V} {a b : ℕ} (hab : a ≤ b) {x : V}
    (h : _root_.GlobalTheory.PhiGam.vv k ^ a • x ∈ N) :
    _root_.GlobalTheory.PhiGam.vv k ^ b • x ∈ N := by
  have key : _root_.GlobalTheory.PhiGam.vv k ^ b • x =
      (PowerSeries.X ^ (b - a) : k⟦X⟧) • (_root_.GlobalTheory.PhiGam.vv k ^ a • x) := by
    rw [← algebraMap_smul k⸨X⸩ (PowerSeries.X ^ (b - a) : k⟦X⟧) (_root_.GlobalTheory.PhiGam.vv k ^ a • x),
      LaurentSeries.coe_algebraMap, ← laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma, smul_smul,
      ← pow_add, Nat.sub_add_cancel hab]
  rw [key]
  exact N.smul_mem _ h
end _root_.GlobalTheory.PhiGam.Close
end GlobalTheory.PhiGam.Close
