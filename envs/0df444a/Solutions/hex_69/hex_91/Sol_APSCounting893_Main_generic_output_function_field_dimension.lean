-- Prove2me | solution 1 for APSCounting893.Main.generic_output_function_field_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:54:01.191161+00:00
-- url     : https://prove2.me/submissions/771052f1-65cf-4603-841f-9d93036a6daf

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
namespace APSCounting893.Main

lemma rationalFunction_trdeg (K : Type) [Field K] (n : ℕ) :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin n) K)) = (n : Cardinal) := by
  let P := MvPolynomial (Fin n) K
  let E := FractionRing P
  letI : Algebra.IsAlgebraic P E := IsLocalization.isAlgebraic E (nonZeroDivisors P)
  have heq := trdeg_add_eq K P (A := E)
  have hz : Algebra.trdeg P E=0 := trdeg_eq_zero
  rw [hz,add_zero] at heq
  rw [MvPolynomial.trdeg_of_isDomain] at heq
  simpa only [Cardinal.mk_fin,Cardinal.lift_natCast] using heq.symm

lemma rationalFunction_trdeg_of_isFractionRing (K : Type) [Field K] (n : ℕ)
    (E : Type) [Field E] [Algebra K E] [Algebra (MvPolynomial (Fin n) K) E]
    [IsScalarTower K (MvPolynomial (Fin n) K) E] [IsFractionRing (MvPolynomial (Fin n) K) E] :
    Algebra.trdeg K E = (n : Cardinal) := by
  let P := MvPolynomial (Fin n) K
  letI : Algebra.IsAlgebraic P E := IsLocalization.isAlgebraic E (nonZeroDivisors P)
  have heq := trdeg_add_eq K P (A := E)
  have hz : Algebra.trdeg P E = 0 := trdeg_eq_zero
  rw [hz,add_zero] at heq
  rw [MvPolynomial.trdeg_of_isDomain] at heq
  simpa only [Cardinal.mk_fin,Cardinal.lift_natCast] using heq.symm

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma generic_output_function_field_dimension_proof (K : Type) [Field K] (n m : ℕ)
    (F : Fin m → MvPolynomial (Fin n) K) :
    let E := FractionRing (MvPolynomial (Fin n) K)
    let L := IntermediateField.adjoin K
      (Set.range (fun i => algebraMap (MvPolynomial (Fin n) K) E (F i)))
    (Algebra.trdeg K L).toNat+(Algebra.trdeg L E).toNat=n := by
  classical
  dsimp only
  let E := FractionRing (MvPolynomial (Fin n) K)
  let L := IntermediateField.adjoin K
    (Set.range (fun i => algebraMap (MvPolynomial (Fin n) K) E (F i)))
  have hTotal : Algebra.trdeg K L+Algebra.trdeg L E=(n : Cardinal) := by
    rw [trdeg_add_eq K L,rationalFunction_trdeg]
  have hL : Algebra.trdeg K L<Cardinal.aleph0 :=
    (self_le_add_right _ _).trans_lt (hTotal ▸ Cardinal.nat_lt_aleph0 n)
  have hE : Algebra.trdeg L E<Cardinal.aleph0 :=
    (self_le_add_left _ _).trans_lt (hTotal ▸ Cardinal.nat_lt_aleph0 n)
  have h := congrArg Cardinal.toNat hTotal
  rw [Cardinal.toNat_add hL hE,Cardinal.toNat_natCast] at h
  exact h
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution (K : Type) [Field K] (n m : ℕ)
    (F : Fin m → MvPolynomial (Fin n) K) :
    let E := FractionRing (MvPolynomial (Fin n) K)
    let L := IntermediateField.adjoin K
      (Set.range (fun i => algebraMap (MvPolynomial (Fin n) K) E (F i)))
    (Algebra.trdeg K L).toNat+(Algebra.trdeg L E).toNat=n := by
  exact generic_output_function_field_dimension_proof K n m F
