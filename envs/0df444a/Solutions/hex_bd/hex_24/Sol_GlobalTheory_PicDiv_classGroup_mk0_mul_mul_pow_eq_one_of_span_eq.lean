-- Prove2me | solution 1 for GlobalTheory.PicDiv.classGroup_mk0_mul_mul_pow_eq_one_of_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:40:33.615996+00:00
-- url     : https://prove2.me/submissions/505a76bb-b570-4ab9-bc8f-6d0f9c3155a7

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_13.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionEmbedding
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeCountGenerates
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupNthPowerOfCodimOneMod
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn
import Definitions.hex_3e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetsMemSubalgebraOfFiniteType
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
import Definitions.hex_77.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebra
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibnizStatement
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPowStatement
import Definitions.hex_0d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOneStatement
import Definitions.hex_43.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibresStatement
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv
namespace GlobalTheory.PicDiv
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    (N : ℕ) (P D C : Ideal A) (f : A) (hP : P ∈ nonZeroDivisors (Ideal A))
    (hD : D ∈ nonZeroDivisors (Ideal A)) (hC : C ∈ nonZeroDivisors (Ideal A))
    (h : Ideal.span {f} = P * D * C ^ N) :
    ClassGroup.mk0 ⟨P, hP⟩ * ClassGroup.mk0 ⟨D, hD⟩ * ClassGroup.mk0 ⟨C, hC⟩ ^ N = 1 := by
  rw [← map_pow, ← map_mul, ← map_mul]
  have hm : P * D * C ^ N ∈ nonZeroDivisors (Ideal A) :=
    mul_mem (mul_mem hP hD) (pow_mem hC N)
  have e : (⟨P, hP⟩ * ⟨D, hD⟩ * ⟨C, hC⟩ ^ N : nonZeroDivisors (Ideal A)) = ⟨P * D * C ^ N, hm⟩ :=
    Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff, ← h]
  exact ⟨⟨f, rfl⟩⟩
end GlobalTheory.PicDiv
