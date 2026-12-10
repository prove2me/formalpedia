-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BlockCapelliWords.isLevPairA_of_lRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:48:52.083873+00:00
-- url     : https://prove2.me/submissions/84c75f49-5a7a-4bc9-8a91-b760decfc8f6

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Definitions.hex_1c.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantReductionReal
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_f1.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_center_UD_le
import Theorems.hex_68.hex_60.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_central_letters
import Theorems.hex_73.hex_a9.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_evB_intertwine
import Theorems.hex_cb.hex_0d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_comm
import Theorems.hex_66.hex_eb.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_single
import Theorems.hex_eb.hex_50.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_levRel_xl
import Theorems.hex_9e.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_mem_of_eb
import Theorems.hex_45.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_qdet_map
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xl_apply
import Theorems.hex_2a.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xs_same
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.REAL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.PairMult.CenScal (UD Ds eb mi eu xl xl_apply xs_same levRel_xl leftMulLetter negRightMulLetterShift central_letters evB_intertwine
  mem_of_eb center_UD_le glHom glHom_comm glHom_single qdet_map)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockCapelliWords
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open UniversalEnvelopingAlgebra
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.BlockCapelliWords
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {lev : Fin n → ℕ}
    {F1 F2 : Fin n → Fin n → Module.End ℂ V} (h : GlobalTheory.CompanionTheory.PairMult.LRel lev F1 F2) : IsLevPairA lev F1 F2 :=
  fun a b c d h1 h2 => ⟨h.1 a b c d h1 h2, h.2.1 a b c d h1 h2, (h.2.2 a b c d h1 h2).eq⟩
end GlobalTheory.CompanionTheory.BlockCapelliWords
