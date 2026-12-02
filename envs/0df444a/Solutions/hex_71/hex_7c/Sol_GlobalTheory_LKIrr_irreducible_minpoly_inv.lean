-- Prove2me | solution 1 for GlobalTheory.LKIrr.irreducible_minpoly_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:24:40.538617+00:00
-- url     : https://prove2.me/submissions/46dce333-34bd-400e-a1cc-747fbf3c3f18

import Mathlib
import Definitions.hex_8d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairOfC
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairHermitianFormInvertibleSimilitudeStatement
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_d2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenvectorOfMinpolyRootHermitianPsiStatement
import Definitions.hex_bc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueNormSqOfSimilitudeHermitianSignatureStatement
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicRootsBddMulIsIntegralStatement
import Definitions.hex_71.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePolynomialsBoundedDenom
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_e7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedDenominatorsNonzeroTerms
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicConjugateOfTrivialisation
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteBadPlacesPairs
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedGammaIrr
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKIrr
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKIrr
theorem _root_.solution (G : HTGroup p) (γ : G.Cˣ) (hirr : Irreducible (minpoly G.F (γ : G.C))) :
    Irreducible (minpoly G.F ((γ⁻¹ : G.Cˣ) : G.C)) := by
  have hi : IsIntegral G.F (γ : G.C) := Algebra.IsIntegral.isIntegral _
  set m := minpoly G.F (γ : G.C) with hmdef
  haveI : Fact (Irreducible m) := ⟨hirr⟩
  have hm0 : m ≠ 0 := minpoly.ne_zero hi
  haveI : FiniteDimensional G.F (AdjoinRoot m) := (AdjoinRoot.powerBasis hm0).finite
  have hz : ∀ a : Polynomial G.F, a ∈ Ideal.span {m} → Polynomial.aeval (γ : G.C) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, minpoly.aeval, zero_mul]
  let f : AdjoinRoot m →ₐ[G.F] G.C := Ideal.Quotient.liftₐ (Ideal.span {m}) (Polynomial.aeval (γ : G.C)) hz
  have ef : f (AdjoinRoot.root m) = γ := by
    show Ideal.Quotient.liftₐ (Ideal.span {m}) (Polynomial.aeval (γ : G.C)) hz
      (Ideal.Quotient.mk _ Polynomial.X) = _
    exact Polynomial.aeval_X _
  have hinj : Function.Injective f := f.toRingHom.injective
  have hr0 : AdjoinRoot.root m ≠ 0 := by
    intro h
    have : (γ : G.C) = 0 := by rw [← ef, h, map_zero]
    exact γ.ne_zero this
  have hinv : f ((AdjoinRoot.root m)⁻¹) = ((γ⁻¹ : G.Cˣ) : G.C) := by
    have h1 : f ((AdjoinRoot.root m)⁻¹) * γ = 1 := by
      rw [← ef, ← map_mul, inv_mul_cancel₀ hr0, map_one]
    calc f ((AdjoinRoot.root m)⁻¹) = f ((AdjoinRoot.root m)⁻¹) * γ * ((γ⁻¹ : G.Cˣ) : G.C) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [h1, one_mul]
  rw [← hinv, minpoly.algHom_eq f hinj]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
end GlobalTheory.LKIrr
