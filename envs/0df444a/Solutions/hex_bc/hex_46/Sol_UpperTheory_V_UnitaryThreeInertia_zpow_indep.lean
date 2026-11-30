-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.zpow_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:29:14.895266+00:00
-- url     : https://prove2.me/submissions/9dc1c9ff-cd8d-4997-81a4-ccab346c262d

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O : Type} [CommRing O] {σ : Type} [Finite σ] (w : σ → ℤ)
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution {A : Type} [CommRing A] (t : (PowerSeries A)ˣ) (ht : (t : PowerSeries A) = PowerSeries.X + 1)
    (T : Finset ℤ) (b : ℤ → A) (h : ∑ j ∈ T, ((t ^ j : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (b j) = 0) :
    ∀ j ∈ T, b j = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨j1, hj1T, hj1⟩ := hcon
  set S := T.filter (fun j => b j ≠ 0) with hS
  have hSne : S.Nonempty := ⟨j1, by simp [hS, hj1T, hj1]⟩
  have hj0S : S.max' hSne ∈ S := S.max'_mem hSne
  set j0 := S.max' hSne with hj0def
  have hj0 : j0 ∈ T ∧ b j0 ≠ 0 := by simpa [hS] using hj0S
  set N : ℤ := ∑ j ∈ T, |j| with hNdef
  have hN : ∀ j ∈ T, 0 ≤ j + N := by
    intro j hj
    have h1 := Finset.single_le_sum (f := fun j => |j|) (fun i _ => abs_nonneg i) hj
    have h2 := neg_abs_le j
    linarith
  have hpow : ∀ j ∈ T, ((t ^ (j + N) : (PowerSeries A)ˣ) : PowerSeries A) =
      (PowerSeries.X + 1) ^ (j + N).toNat := by
    intro j hj
    rw [← ht, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (hN j hj)]
  have h2 : ∑ j ∈ T, (PowerSeries.X + 1 : PowerSeries A) ^ (j + N).toNat * PowerSeries.C (b j) = 0 := by
    have h3 := congrArg (fun y => ((t ^ N : (PowerSeries A)ˣ) : PowerSeries A) * y) h
    simp only [mul_zero, Finset.mul_sum] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hpow j hj, add_comm j N, zpow_add, Units.val_mul]
    ring
  have hc : ∀ k M : ℕ, PowerSeries.coeff M ((PowerSeries.X + 1 : PowerSeries A) ^ k) = (k.choose M : A) := by
    intro k M
    have e : (PowerSeries.X + 1 : PowerSeries A) ^ k = (((Polynomial.X + 1) ^ k : Polynomial A) : PowerSeries A) := by
      simp
    rw [e, Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow]
  have h3 := congrArg (PowerSeries.coeff (j0 + N).toNat) h2
  rw [map_sum, map_zero] at h3
  rw [Finset.sum_eq_single j0] at h3
  · rw [PowerSeries.coeff_mul_C, hc, Nat.choose_self, Nat.cast_one, one_mul] at h3
    exact hj0.2 h3
  · intro j hj hne
    rw [PowerSeries.coeff_mul_C, hc]
    by_cases hb : b j = 0
    · simp [hb]
    · have hjS : j ∈ S := by simp [hS, hj, hb]
      have hle : j ≤ j0 := S.le_max' j hjS
      have hlt : j < j0 := lt_of_le_of_ne hle hne
      have ha := hN j hj
      have hb' := hN j0 hj0.1
      have hlt' : (j + N).toNat < (j0 + N).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hlt', Nat.cast_zero, zero_mul]
  · intro hn
    exact absurd hj0.1 hn
end UpperTheory.V.UnitaryThreeInertia
