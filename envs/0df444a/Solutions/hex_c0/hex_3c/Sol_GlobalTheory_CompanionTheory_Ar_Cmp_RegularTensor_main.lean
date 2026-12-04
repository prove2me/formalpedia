-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:31:16.776853+00:00
-- url     : https://prove2.me/submissions/4b272f59-8fc8-4aad-bd2a-c40b149ae6a7

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Theorems.hex_74.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RegularTensor_natDegree_minpoly_eq_of_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor
theorem _root_.solution : ∀ (k Ω L : Type) [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L] [FiniteDimensional k L], (∀ x : Ω, IsAlgebraic k x → x ∈ Set.range (algebraMap k Ω)) → IsField (TensorProduct k Ω L) := by
  intro k Ω L _ _ _ _ _ _ _ h
  let A := AlgebraicClosure Ω
  let ψ : L →ₐ[k] A := IsAlgClosed.lift
  let pb := Field.powerBasisOfFiniteOfSeparable k L
  let m : Ω ⊗[k] L →ₐ[Ω] A :=
    Algebra.TensorProduct.lift (Algebra.ofId Ω A) ψ fun _ _ => Commute.all _ _
  let b := Algebra.TensorProduct.basis Ω pb.basis
  have hd : (minpoly Ω (ψ pb.gen)).natDegree = pb.dim := by
    rw [natDegree_minpoly_eq_of_closed h (pb.isIntegral_gen.map ψ),
      minpoly.algHom_eq ψ ψ.toRingHom.injective, pb.natDegree_minpoly]
  have li : LinearIndependent Ω (m.toLinearMap ∘ b) := by
    have h1 := (linearIndependent_pow (K := Ω) (ψ pb.gen)).comp (Fin.cast hd.symm)
      (Fin.cast_injective _)
    convert h1 using 1
    funext i
    simp [m, b]
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 : Finsupp.linearCombination Ω (m.toLinearMap ∘ b) (b.repr x) = 0 := by
      rw [← Finsupp.apply_linearCombination, b.linearCombination_repr]
      exact hx
    exact b.repr.map_eq_zero_iff.1 (linearIndependent_iff.1 li _ h2)
  have : IsDomain (Ω ⊗[k] L) := hinj.isDomain m.toRingHom
  exact Algebra.TensorProduct.isField_of_isAlgebraic k Ω L (Or.inr inferInstance)
end GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor
