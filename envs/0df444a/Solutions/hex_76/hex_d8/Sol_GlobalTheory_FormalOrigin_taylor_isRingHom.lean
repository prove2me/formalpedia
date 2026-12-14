-- Prove2me | solution 1 for GlobalTheory.FormalOrigin.taylor_isRingHom
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:50:23.165965+00:00
-- url     : https://prove2.me/submissions/aed8528f-303a-4e2b-84f8-32797f5d0be4

import Theorems.hex_54.hex_e2.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_mul
import Theorems.hex_b3.hex_26.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_one
import Theorems.hex_8a.hex_87.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_add
import Theorems.hex_89.hex_b6.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_factor_identity
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_bf.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqIteratePrimeCharP
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHom
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
noncomputable section
open GlobalTheory GlobalTheory.FormalOrigin
open Finset TaylorRingHom

namespace _root_.GlobalTheory.FormalOrigin
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ B] (n : ℕ) (ev : A →+* B)
    (ds : Fin n → Derivation ℤ A A), ∃ T : A →+* MvPowerSeries (Fin n) B, ∀ f, T f = taylor ev (fun i => ⇑(ds i)) f := by
  intro A B _ _ _ n ev ds
  have hc : ∀ (f : A) (α : Fin n →₀ ℕ), MvPowerSeries.coeff α (taylor ev (fun i => ⇑(ds i)) f) =
      (∏ i, ((α i).factorial : ℚ))⁻¹ • ev (iterOp (fun i => ⇑(ds i)) α f) := fun f α => rfl
  have h0 : ∀ α : Fin n →₀ ℕ, iterOp (fun i => ⇑(ds i)) α (0 : A) = 0 := by
    intro α
    have h := GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_add ds α (0 : A) 0
    rw [add_zero] at h
    have h' : iterOp (fun i => ⇑(ds i)) α (0 : A) + 0 =
        iterOp (fun i => ⇑(ds i)) α (0 : A) + iterOp (fun i => ⇑(ds i)) α (0 : A) := by
      rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  refine ⟨{ toFun := taylor ev (fun i => ⇑(ds i)),
            map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun f => rfl⟩
  · ext α
    rw [hc, GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_one, MvPowerSeries.coeff_one]
    by_cases h : α = 0
    · rw [if_pos h, if_pos h, h, map_one]
      simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one,
        Finset.prod_const_one, inv_one, one_smul]
    · rw [if_neg h, if_neg h, map_zero, smul_zero]
  · intro f g
    ext α
    rw [MvPowerSeries.coeff_mul, hc, GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_mul, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hc, hc, map_nsmul, map_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      GlobalTheory.FormalOrigin.TaylorRingHom.factor_identity α p hp', smul_mul_smul_comm]
  · ext α
    rw [hc, h0, map_zero, smul_zero, map_zero]
  · intro f g
    ext α
    rw [map_add, hc, hc, hc, GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_add, map_add, smul_add]
end _root_.GlobalTheory.FormalOrigin
