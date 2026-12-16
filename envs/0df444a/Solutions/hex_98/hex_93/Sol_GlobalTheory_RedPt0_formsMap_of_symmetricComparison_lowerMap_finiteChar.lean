-- Prove2me | solution 1 for GlobalTheory.RedPt0.formsMap_of_symmetricComparison_lowerMap_finiteChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:21:57.733718+00:00
-- url     : https://prove2.me/submissions/b3100651-1f6d-400b-b749-297b17cb4ea4

import Mathlib
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_a6.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SymmetricLevelClausesHold
import Definitions.hex_4b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPendingObjectSymmetricFormsLevel
import Definitions.hex_e3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapOfSymmetricComparisonLowerMapFiniteChar
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_36.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_Br_symmetric_level_clauses_hold
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_91.hex_31.Thm_Formalism_MainNotions_UnusedSlot33_classMap_estimate_of_partial
import Theorems.hex_4f.hex_ec.Thm_Formalism_MainNotions_flipTwoThree_classMap_estimate_of_partial
import Theorems.hex_b8.hex_ff.Thm_Formalism_MainNotions_product_first_zeroth_parts_classMap_estimate_of_partial
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_97.hex_25.Thm_GlobalTheory_RedPt0Pend_exists_integralPendingObject_symmetricFormsLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
open GlobalTheory GlobalTheory.RedPt0
namespace GlobalTheory.RedPt0
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (Tf : FormsTiedSym D u Ch chOf), Formalism.L2.Rows.LowerMapTieS Tf → Formalism.L2.Ker.BeOnTie D u → (∃ n : ℕ, 0 < n ∧ ∀ x : (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U, (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi x : ℂˣ) : ℂ) ^ n = 1 ∧ ∃ r : D.what₂.LL, D.what₂.embLL r = (((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi x : ℂˣ) : ℂ)) → Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u := by
  intro D u Ch chOf Tf hL hB hC
  obtain ⟨P, h4⟩ := GlobalTheory.RedPt0Pend.exists_integralPendingObject_symmetricFormsLevel D u Ch chOf Tf hL hB hC
  exact Formalism.MainNotions.product_first_zeroth_parts.classMap_estimate_of_partial P h4 (Formalism.L2.GlobalTheoryTheory.Br.symmetric_level_clauses_hold D u Ch chOf Tf hL hB)
end GlobalTheory.RedPt0
