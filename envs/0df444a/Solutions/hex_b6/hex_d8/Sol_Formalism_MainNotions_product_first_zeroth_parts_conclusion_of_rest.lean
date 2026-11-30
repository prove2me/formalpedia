-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.conclusion_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:09:48.615543+00:00
-- url     : https://prove2.me/submissions/c4c51944-4e1d-49cf-b925-0da7b58b9553

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_4d.hex_ee.Thm_Formalism_MainNotions_product_first_zeroth_parts_finiteModel_of_heckeEstimate
import Theorems.hex_5e.hex_17.Thm_Formalism_MainNotions_product_first_zeroth_parts_baseChange_preserves_unitary_of
import Theorems.hex_d8.hex_44.Thm_Formalism_MainNotions_product_first_zeroth_parts_DiaMul_of
import Theorems.hex_a8.hex_bd.Thm_Formalism_MainNotions_product_first_zeroth_parts_heckeValue_estimate_of_record_value
import Theorems.hex_63.hex_2b.Thm_Formalism_MainNotions_product_first_zeroth_parts_latticeChain_succ_of_partial
import Theorems.hex_73.hex_56.Thm_Formalism_MainNotions_product_first_zeroth_parts_Rat0_of_Int
import Theorems.hex_d9.hex_8b.Thm_Formalism_MainNotions_product_first_zeroth_parts_slopeEstimate_of_lemmaB_slopeLine
import Theorems.hex_46.hex_d7.Thm_Formalism_MainNotions_product_first_zeroth_parts_KFi_of
import Theorems.hex_9b.hex_54.Thm_Formalism_MainNotions_product_first_zeroth_parts_FiSt_of
import Theorems.hex_f9.hex_2b.Thm_Formalism_MainNotions_product_first_zeroth_parts_ramifiedLattice_of_chain_estimates
import Theorems.hex_29.hex_1e.Thm_Formalism_MainNotions_product_first_zeroth_parts_classMap_estimate_of_admissible
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_PrimeDegreeVariant_baseChange_preserves_unitary_of
import Theorems.hex_fd.hex_3d.Thm_Formalism_MainNotions_PrimeDegreeVariant_latticeChain_succ_of_partial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) (hS : HidaSetting D u) (hA : AdmE D u) (h : Rest D u C) : Conclusion₂ D u (C + 1) := by
  obtain ⟨hd, hX, hU, hUC, hI4, hI5, ⟨W⟩, hμ, hB, h3a, h4X, hKD, h6, h5S⟩ := h
  have hC1 : 0 ≤ C + 1 := by linarith
  have hF := FiSt_of hI5 hd
  have hKF := KFi_of C h3a
  have hM := DiaMul_of hF hU
  have h1 := baseChange_preserves_unitary_of hF hM hX hU hUC hI4 hI5 (Rat0_of_Int hI5)
  have h3 := latticeChain_succ_of_partial C hC h3a
  have h4 := heckeValue_estimate_of_record_value (C + 1) hC1 h4X hKD hKF
  exact ⟨h1, slopeEstimate_of_lemmaB_slopeLine hS W hμ hB h1, h3, h4, ramifiedLattice_of_chain_estimates (C + 1) hC1 hS hKF hB h1 h3 h4X, classMap_estimate_of_admissible hA h6,
    finiteModel_of_heckeEstimate hF hM hX hU (C + 1) h4, h4X, h5S⟩
end Formalism.MainNotions.product_first_zeroth_parts
