-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__isRed_54b31a86eb84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:20:45.270353+00:00
-- url     : https://prove2.me/submissions/7d3d6f98-cbab-4c70-b323-328a3b938f0a

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_6e.hex_5b.Thm_P2M_GlobalTheory_FunObj_Comparison__vEq_f8872232cb40
import Theorems.hex_54.hex_2e.Thm_P2M_GlobalTheory_FunObj_Comparison__cptO_mem_77f48680297a
import Theorems.hex_73.hex_3c.Thm_P2M_GlobalTheory_FunObj_Comparison__v_lt_one_congr_98c62069ebba
import Theorems.hex_5f.hex_79.Thm_P2M_GlobalTheory_FunObj_Comparison__exists_resS_eq_ae85b2a3bbdf
import Theorems.hex_c3.hex_da.Thm_P2M_GlobalTheory_FunObj_Comparison__mk_eq_zero_iff_9001e20ae17a
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f2.hex_bb.Thm_Formalism_TwoAdicCyclotomicDecomposition_TwoAdicValuation_vEq
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution (w : Pl D.host.E) : IsRed (resS D.host.F w) (cptO w) := by
  refine ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 w.isMaximal,
    fun s => (vEq w).le_one_iff_le_one.2 (cptO_mem w s), fun s => ?_⟩
  obtain ⟨a, h1, h2⟩ := exists_resS_eq w s
  exact ((iff_of_eq (congrArg (· = 0) h1)).trans (mk_eq_zero_iff w a)).trans
    ((v_lt_one_congr h2).trans (vEq w).lt_one_iff_lt_one.symm)
end GlobalTheory.FunObj.Comparison₂
