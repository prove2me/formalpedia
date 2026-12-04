-- Prove2me | solution 1 for GlobalTheory.ChowExists.degree_eq_hilbertDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:12:16.641194+00:00
-- url     : https://prove2.me/submissions/d3e43c57-5952-4025-8f00-82a2ade92d9a

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_7b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormOfHomogeneousPrimeKrullDim
import Definitions.hex_b4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyConeIdealEqFieldDegree
import Definitions.hex_ab.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldDegreeLeChowFormDegreeAlgebraicPoint
import Definitions.hex_9a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPoint
import Definitions.hex_93.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyMapBaseChange
import Definitions.hex_92.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeMapRationalFunctionsGenericLinearFormNotM
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeSaturationGenericHyperplaneSection
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturation
import Definitions.hex_89.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormGenericHyperplaneSection
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Theorems.hex_dd.hex_85.Thm_GlobalTheory_ChowExists_ringKrullDim_of_isChowFormInt
import Theorems.hex_d7.hex_c7.Thm_GlobalTheory_ChowExists_degree_eq_coeff
import Theorems.hex_56.hex_41.Thm_GlobalTheory_cast_hilbertDegree_of_degree_eq
import Theorems.hex_0e.hex_2c.Thm_GlobalTheory_degree_idealHilbertPoly_eq_of_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChowExists
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.ChowExists
theorem _root_.solution [CharZero K] {P : Ideal (MvPolynomial (Fin N) K)} [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule (Fin N) K)) {D δ : ℕ}
    {f : MvPolynomial (Fin (D + 1) × Fin N) K} (h : IsChowFormInt P D δ f) : δ = hilbertDegree P := by
  have hP' := fun g hg n => homogeneousComponent_mem_of_mem hP (p := g) hg n
  have h1 := degree_eq_coeff D K P hP' δ f h
  rw [← cast_hilbertDegree_of_degree_eq hP
    (degree_idealHilbertPoly_eq_of_isPrime hP (ringKrullDim_of_isChowFormInt hP' h))] at h1
  exact_mod_cast h1
end GlobalTheory.ChowExists
