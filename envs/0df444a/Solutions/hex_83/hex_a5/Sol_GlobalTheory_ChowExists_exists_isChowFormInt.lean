-- Prove2me | solution 1 for GlobalTheory.ChowExists.exists_isChowFormInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:43:43.038724+00:00
-- url     : https://prove2.me/submissions/df8e51cd-8918-4459-b70d-548898d623bc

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
import Theorems.hex_86.hex_01.Thm_GlobalTheory_ChowExists_degree_eq_hilbertDegree
import Theorems.hex_28.hex_09.Thm_GlobalTheory_ChowHt_exists_isChowFormInt_of_ringKrullDim_eq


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
theorem _root_.solution [CharZero K] {P : Ideal (MvPolynomial (Fin N) K)} (hp : P.IsPrime)
    (hP : P.IsHomogeneous (homogeneousSubmodule (Fin N) K)) {D : ℕ}
    (hD : ringKrullDim (MvPolynomial (Fin N) K ⧸ P) = (D + 1 : ℕ)) :
    ∃ f : MvPolynomial (Fin (D + 1) × Fin N) K, IsChowFormInt P D (hilbertDegree P) f := by
  obtain ⟨δ, f, hf⟩ := exists_isChowFormInt_of_ringKrullDim_eq K N D P hp
    (fun g hg n => homogeneousComponent_mem_of_mem hP hg n) hD
  exact ⟨f, degree_eq_hilbertDegree hP hf ▸ hf⟩
end GlobalTheory.ChowExists
