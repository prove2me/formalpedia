-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.thL_mem_iwGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:35:54.45568+00:00
-- url     : https://prove2.me/submissions/ae4fb1a8-36b7-4730-b2bb-6ce7aeccfe59

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_7d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreservingStatement
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_ef.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteriaStatement
import Definitions.hex_89.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutativeStatement
import Definitions.hex_ad.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_ThetaFacts
import Theorems.hex_85.hex_6f.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_thL_apply
import Theorems.hex_d8.hex_21.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_v_sign_cj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_71.hex_14.Thm_GlobalTheory_T_iwahori_and_maximal_compact_criteria


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.PRep GlobalTheory.SmGL
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (w : Pl E) (hw : ¬ IsSplitAt w) (n : ℕ) {g : GLw n w} (hg : g ∈ iwGL n w) :
    thL n w g ∈ iwGL n w := by
  have hE := fun x : GLw n w => (GlobalTheory.T.iwahori_and_maximal_compact_criteria E w n x).1
  obtain ⟨g1, g2, -⟩ := (hE g).1 hg
  obtain ⟨-, -, h3⟩ := (hE g⁻¹).1 (inv_mem hg)
  refine (hE _).2 ⟨fun i j => ?_, fun i j => ?_, fun i j hij => ?_⟩
  · rw [thL_apply w hw, v_sign_cj]
    exact g2 _ _
  · rw [← map_inv, thL_apply w hw, v_sign_cj, inv_inv]
    exact g1 _ _
  · rw [thL_apply w hw, v_sign_cj]
    exact h3 _ _ (Fin.rev_lt_rev.2 hij)
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
