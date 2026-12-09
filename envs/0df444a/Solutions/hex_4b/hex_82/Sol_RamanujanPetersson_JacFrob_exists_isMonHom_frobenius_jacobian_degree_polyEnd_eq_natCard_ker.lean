-- Prove2me | solution 1 for RamanujanPetersson.JacFrob.exists_isMonHom_frobenius_jacobian_degree_polyEnd_eq_natCard_ker
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:49:53.007893+00:00
-- url     : https://prove2.me/submissions/e656812d-ea37-484d-b552-1ec343cb3245

import Mathlib
import Definitions.hex_0a.hex_46.Def_RPLib_F2_064

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

open Polynomial CategoryTheory Limits AlgebraicGeometry MonoidalCategory RamanujanPetersson

theorem solution
    (Fq : Type*) [Field Fq] [Fintype Fq]
    (F : Type*) [Field F] [Algebra Fq F] [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F]
    [Algebra (RatFunc Fq) F] [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F]
    [FunctionField Fq F] [Algebra.IsSeparable (RatFunc Fq) F]
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
    (hk : algebraicClosure Fq F = ⊥) :
    ∃ π : JacComplete.Jac (JacFrob.kbar Fq Ω) (JacFrob.Fbar Fq F Ω) ⟶
        JacComplete.Jac (JacFrob.kbar Fq Ω) (JacFrob.Fbar Fq F Ω),
      IsMonHom π ∧
      (∀ a : 𝟙_ (Over (Spec (.of (JacFrob.kbar Fq Ω)))) ⟶
          JacComplete.Jac (JacFrob.kbar Fq Ω) (JacFrob.Fbar Fq F Ω),
        (JacFrob.Psi0Equiv Fq F Ω hk).symm
            (Multiplicative.toAdd (JacComplete.jacPicEquiv _ _ (a ≫ π))) =
          JacFrob.piBar0 Fq F Ω hk ((JacFrob.Psi0Equiv Fq F Ω hk).symm
            (Multiplicative.toAdd (JacComplete.jacPicEquiv _ _ a)))) ∧
      ∀ P : ℤ[X], ¬ ((ringChar Fq : ℕ) : ℤ) ∣ P.coeff 0 →
        IsogDegA.degree (IsogDegB.polyEnd π P).left =
          Nat.card (LinearMap.ker (aeval (JacFrob.piBar0 Fq F Ω hk) P)) := by
  exact ⟨JacFrob.piJ Fq F Ω hk, inferInstance, JacFrob.Psi0Equiv_symm_piJ Fq F Ω hk,
    JacFrob.degree_polyEnd_piJ Fq F Ω hk⟩
