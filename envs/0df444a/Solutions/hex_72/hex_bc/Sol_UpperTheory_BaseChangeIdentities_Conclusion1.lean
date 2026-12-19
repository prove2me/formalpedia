-- Prove2me | solution 1 for UpperTheory.BaseChangeIdentities.Conclusion1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:07:12.442858+00:00
-- url     : https://prove2.me/submissions/8e6bf2f5-356a-4ba0-b640-22d39326335d

import Definitions.hex_44.hex_39.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowCondition
import Definitions.hex_97.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowAsc
import Definitions.hex_d0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfPublishedStatement
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_5b.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSwap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ed.hex_fb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_baseChange_preserves_unitary_of
import Theorems.hex_66.hex_d4.Thm_Formalism_MainNotions_HereditaryPositivity_baseChange_preserves_unitary_of
import Theorems.hex_90.hex_89.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_baseChange_preserves_unitary_of
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_PrimeDegreeVariant_baseChange_preserves_unitary_of
import Theorems.hex_21.hex_35.Thm_Formalism_MainNotions_StandardLattice_baseChange_preserves_unitary_of
import Theorems.hex_0f.hex_d1.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_baseChange_preserves_unitary_of
import Theorems.hex_18.hex_00.Thm_Formalism_MainNotions_flipTwoThree_baseChange_preserves_unitary_of
import Theorems.hex_5e.hex_17.Thm_Formalism_MainNotions_product_first_zeroth_parts_baseChange_preserves_unitary_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_81.hex_a4.Thm_UpperTheory_BaseChangeIdentities_ascComp
import Theorems.hex_1f.hex_7c.Thm_UpperTheory_BaseChangeIdentities_baseChange_preserves_unitary_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.BaseChangeIdentities
namespace UpperTheory.BaseChangeIdentities
theorem _root_.solution : DefiniteN → GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
    GlobalTheory.Published.DiscreteSpectrumGL → GlobalTheory.Published.GenericUnitaryDualGL → GlobalTheory.Published.StandardCosocleGL →
    ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (A : AUSide D),
      CGTrue hL D T → AUTrue hL D T A → SphericalInertData.Conclusion1 D :=
  fun h _ _ => baseChange_preserves_unitary_of ascComp h
end UpperTheory.BaseChangeIdentities
