-- Prove2me | solution 1 for GlobalTheory.valuativeChart_exists_fg_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:09:06.339196+00:00
-- url     : https://prove2.me/submissions/0b6ac8b7-0266-4662-b7d4-f126f3c3c0a3

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteTypeSubalgebraValuationLeOne
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteTypeValuationCenter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_6b.Thm_GlobalTheory_FractionalParts_exists_finiteType_subalgebra_valuation_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (A B k : Type) [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
      [Algebra.EssFiniteType A B] [Field k] (φ : B →+* k) (V : ValuationSubring k),
      RingHom.ker φ = maximalIdeal B → (∀ a : A, V.valuation (φ (algebraMap A B a)) ≤ 1) →
      ∃ C : Subalgebra A B, Algebra.FiniteType A C ∧ (∀ c ∈ C, V.valuation (φ c) ≤ 1) ∧
        ∀ b : B, ∃ a ∈ C, ∃ s ∈ C, IsUnit s ∧ s * b = a := by
  first
  | exact @_root_.GlobalTheory.FractionalParts.exists_finiteType_subalgebra_valuation_le_one
  | exact _root_.GlobalTheory.FractionalParts.exists_finiteType_subalgebra_valuation_le_one
  | (apply _root_.GlobalTheory.FractionalParts.exists_finiteType_subalgebra_valuation_le_one <;> assumption)
  | (intros; apply _root_.GlobalTheory.FractionalParts.exists_finiteType_subalgebra_valuation_le_one <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FractionalParts.exists_finiteType_subalgebra_valuation_le_one <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FractionalParts.exists_finiteType_subalgebra_valuation_le_one ..)
end GlobalTheory
