-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.formsMap_at_every_trueColumnMember
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:18:46.211489+00:00
-- url     : https://prove2.me/submissions/cab1ff8a-c160-423a-bb3e-ed06d5a36a92

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapOfSymmetricComparisonLowerMapFiniteChar
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumns
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerMapTie
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChiLastStepFiniteOrderSymTie
import Definitions.hex_82.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimitiveRootsCoeffFieldTrueColumns
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BranchingNormIdentityTrueColumnsMembers
import Definitions.hex_da.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapAtEveryTrueColumnMember
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_Mem_Col2_LowerTie_lowerMap_tie
import Theorems.hex_9c.hex_85.Thm_GlobalTheory_Mem_Col2_TC_beOnTie_true
import Theorems.hex_be.hex_7b.Thm_GlobalTheory_Mem_Col2_TC_colsTiedSym_std
import Theorems.hex_98.hex_93.Thm_GlobalTheory_RedPt0_formsMap_of_symmetricComparison_lowerMap_finiteChar
import Theorems.hex_d9.hex_1a.Thm_GlobalTheory_chi_last_step_finite_order_symTie
import Theorems.hex_04.hex_5b.Thm_GlobalTheory_trueCols_exists_primitiveRoots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws)
    (Z : TC.Later B (I.cols l)) (u : (I.rec7 l Z).what₂.Word), Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 (I.rec7 l Z) u := by
  intro B X I hOk hP l Z u
  obtain ⟨C, hC, -⟩ := GlobalTheory.Mem.Col2.TC.colsTiedSym_std I hOk hP l Z
  have hF := hC u
  have hL := GlobalTheory.Mem.Col2.LowerTie.lowerMap_tie I hOk hP l Z u _ _ (C.forms u) hF
  have hB := GlobalTheory.Mem.Col2.TC.beOnTie_true I hOk hP l Z u
  have hR : ∀ i, (∃ ζ : (I.rec7 l Z).what₂.LL, IsPrimitiveRoot ζ ((I.rec7 l Z).host.g i)) ∧
      ∃ ζ : (I.rec7 l Z).what₂.LL, IsPrimitiveRoot ζ ((I.rec7 l Z).host.g i - 1) :=
    fun i => GlobalTheory.trueCols_exists_primitiveRoots I hOk l Z i
  exact GlobalTheory.RedPt0.formsMap_of_symmetricComparison_lowerMap_finiteChar (I.rec7 l Z) u _ _ (C.forms u) hL hB
    (GlobalTheory.chi_last_step_finite_order_symTie (I.rec7 l Z) u _ _ (C.forms u) hR)
end GlobalTheory.Mem.Col2.TC
