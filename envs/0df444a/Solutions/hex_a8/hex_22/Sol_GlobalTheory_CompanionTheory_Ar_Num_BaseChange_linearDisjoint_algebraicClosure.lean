-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.linearDisjoint_algebraicClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:48.104142+00:00
-- url     : https://prove2.me/submissions/21cb691d-5c5a-4293-9821-f9d420ae014d

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_74.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RegularTensor_natDegree_minpoly_eq_of_closed
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open scoped IntermediateField
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution {F Ω L : Type} [Field F] [CharZero F] [Field Ω] [Field L]
    [Algebra F Ω] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L]
    (h : ∀ a : Ω, IsAlgebraic F a → a ∈ Set.range (algebraMap F Ω)) :
    (algebraicClosure F L).LinearDisjoint Ω := by
  have : Algebra.IsIntegral F (algebraicClosure F L).toSubalgebra :=
    (algebraicClosure.isAlgebraic F L).isIntegral
  refine Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left _ _ fun B hB _ => ?_
  have halg : B.IsAlgebraic := fun x hx => (mem_algebraicClosure_iff (F := F)).1 (hB hx)
  let M : IntermediateField F L := halg.toIntermediateField
  haveI : FiniteDimensional F M := ‹Module.Finite F B›
  change M.LinearDisjoint Ω
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F M
  have hi : IsIntegral F (θ : L) := (Algebra.IsIntegral.isIntegral (R := F) θ).map M.val
  have e : F⟮(θ : L)⟯ = M := by
    have := congrArg (IntermediateField.lift (F := M)) hθ
    simpa using this
  rw [← e]
  refine IntermediateField.LinearDisjoint.of_basis_left
    (IntermediateField.adjoin.powerBasis hi).basis ?_
  have hd := GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor.natDegree_minpoly_eq_of_closed (k := F) (F := Ω) h hi
  have hl := linearIndependent_pow (K := Ω) (θ : L)
  rw [hd] at hl
  have he : (F⟮(θ : L)⟯.val ∘ (IntermediateField.adjoin.powerBasis hi).basis) =
      fun i : Fin (IntermediateField.adjoin.powerBasis hi).dim => (θ : L) ^ (i : ℕ) := by
    funext i
    simp
  rw [he]
  exact hl
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
