-- Prove2me | solution 1 for GlobalTheory.PicDiv.prod_maximal_mem_nonZeroDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:40:34.958442+00:00
-- url     : https://prove2.me/submissions/34133258-1e37-4456-ba9f-f4d9258efa25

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
import Theorems.hex_4b.hex_4d.Thm_GroundTheory_FunctionField_Place_eq_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv
namespace GlobalTheory.PicDiv
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    {I : Type} [Fintype I] (Q : I → Ideal A) (hQ : ∀ i, (Q i).IsMaximal)
    (P₀ : Ideal A) (hP₀ : P₀.IsMaximal) (h₀ : P₀ ≠ ⊥) :
    (∏ i, Q i) ∈ nonZeroDivisors (Ideal A) := by
  refine prod_mem fun i _ => mem_nonZeroDivisors_of_ne_zero ?_
  intro hi
  have hb : (⊥ : Ideal A).IsMaximal := by
    have := hQ i
    rwa [hi] at this
  exact h₀ (hb.eq_of_le hP₀.ne_top bot_le).symm
end GlobalTheory.PicDiv
