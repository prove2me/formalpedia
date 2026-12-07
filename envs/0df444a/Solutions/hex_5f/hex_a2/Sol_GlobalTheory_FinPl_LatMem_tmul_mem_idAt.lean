-- Prove2me | solution 1 for GlobalTheory.FinPl.LatMem.tmul_mem_idAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:13:52.724241+00:00
-- url     : https://prove2.me/submissions/b5ce315e-441c-4c2f-8a5f-9d1b95b9781b

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl Matrix
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatMem
variable {D : D7}
namespace GlobalTheory.FinPl.LatMem
theorem _root_.solution {P : Pl D → Prop} {α : Af D.host.F} (hα : ∀ v, ¬ P v → evalV D.host.F v α = 0) (e : D.host.E) :
    pairA D.host.F 0 α ⊗ₜ[D.host.F] e ∈ idAt D P := by
  refine mem_idAt_iff.2 ⟨?_, fun w hw => ?_⟩
  · change fstA D.host.F (pairA D.host.F 0 α) ⊗ₜ[D.host.F] e = 0
    exact TensorProduct.zero_tmul _ _
  · change evalV D.host.F w α ⊗ₜ[D.host.F] e = 0
    rw [hα w hw, TensorProduct.zero_tmul]
end GlobalTheory.FinPl.LatMem
