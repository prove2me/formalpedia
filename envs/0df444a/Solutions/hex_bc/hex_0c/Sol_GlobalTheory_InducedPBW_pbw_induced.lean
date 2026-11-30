-- Prove2me | solution 1 for GlobalTheory.InducedPBW.pbw_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:24:08.347644+00:00
-- url     : https://prove2.me/submissions/0eb38da8-620c-4e02-b41c-9e83e7c053c4

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_8f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeSingleAdd
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
import Theorems.hex_76.hex_15.Thm_GlobalTheory_InducedPBW_Injective_symmetrisation_injective
import Theorems.hex_02.hex_0b.Thm_GlobalTheory_InducedPBW_Onto_indF_eq_sup
import Theorems.hex_8c.hex_28.Thm_GlobalTheory_InducedPBW_iSup_indF_eq_top
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_InducedPBW_symbolCongr
import Theorems.hex_f2.hex_d0.Thm_GlobalTheory_InducedPBW_symmetrisation_equivariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW
namespace GlobalTheory.InducedPBW
theorem _root_.solution : admQ8 := by
  unfold admQ8
  intro p q V _ _ act h
  have hs := symbolCongr p q V act
  refine ⟨iSup_indF_eq_top p q V act, fun k => ⟨Onto.indF_eq_sup p q V act hs k,
    fun z hz hz' => Injective.symmetrisation_injective act h hs k z hz hz',
    fun Y hY z hz => symmetrisation_equivariant p q V act hs k Y hY z hz⟩⟩
end GlobalTheory.InducedPBW
