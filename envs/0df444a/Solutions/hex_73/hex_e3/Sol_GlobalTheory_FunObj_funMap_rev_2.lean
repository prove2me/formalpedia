-- Prove2me | solution 2 for GlobalTheory.FunObj.funMap_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:49:07.244969+00:00
-- url     : https://prove2.me/submissions/c2e889a7-6d39-4ce8-bf35-dd638635f30b

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_94.hex_30.Thm_GlobalTheory_FunObj_funMap_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {n e : ℕ}
namespace GlobalTheory.FunObj
theorem _root_.solution (A B : Submodule O (MP O n)) (h : ∀ g ∈ B, ∃ f ∈ A, (genM O n).det ^ e * g = cofAct O n f) :
    ∀ g ∈ B.map (mapAlgHom (Algebra.ofId O K)).toLinearMap, ∃ f ∈ A.map (mapAlgHom (Algebra.ofId O K)).toLinearMap,
      (genM K n).det ^ e * g = cofAct K n f := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨f, hf, hfg⟩ := h g hg
  exact ⟨_, ⟨f, hf, rfl⟩, funMap_rel hfg⟩
end GlobalTheory.FunObj
