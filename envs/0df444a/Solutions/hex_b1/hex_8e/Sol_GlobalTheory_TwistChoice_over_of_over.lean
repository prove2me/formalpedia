-- Prove2me | solution 1 for GlobalTheory.TwistChoice.over_of_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:06:35.471472+00:00
-- url     : https://prove2.me/submissions/c55c24b7-4d91-4cac-ae38-34031813671c

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_77.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDeterminaStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameInertiaElementAtAuxiliaryPrime
import Definitions.hex_0c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissibleStatement
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryPlaceFamilyAtLevelMono
import Theorems.hex_82.hex_b6.Thm_GlobalTheory_TwistChoice_isConjPl_symm
import Theorems.hex_8b.hex_6a.Thm_GlobalTheory_TwistChoice_isConjPl_unique
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_ToricFactor_isConjPl_symm
import Theorems.hex_44.hex_e7.Thm_GlobalTheory_ToricFactor_isConjPl_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {P P' v : PlE D.host} (h : Over P v) (h' : Over P' v) : Over P P' := by
  rcases h with rfl | h <;> rcases h' with rfl | h'
  · exact Or.inl rfl
  · exact Or.inr (isConjPl_symm h')
  · exact Or.inr h
  · exact Or.inl (isConjPl_unique (isConjPl_symm h') (isConjPl_symm h))
end GlobalTheory.TwistChoice
