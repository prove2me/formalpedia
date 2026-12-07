-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowStdGrp.ptHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:07:01.660293+00:00
-- url     : https://prove2.me/submissions/953f54b9-3e4e-4bd4-9d61-ab0d81eed3a0

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_4d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryGroupsEquivUnitFormGramOne
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Definitions.hex_5a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivRowStageUnitaryStandardAdelic
import Theorems.hex_01.hex_0d.Thm_GlobalTheory_Mem_R3_RowStdGrp_ptE_eq_castGL
import Theorems.hex_83.hex_9f.Thm_GlobalTheory_Mem_R3_RowStdGrp_ptHom_val
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_3e.hex_0e.Thm_GlobalTheory_Mem_ColAd_Near_change
import Theorems.hex_65.hex_13.Thm_GlobalTheory_Mem_R3_LiftBrg_castGL_mem_UA_std
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a8.hex_ab.Thm_P2M_GlobalTheory_Mem_R3_LiftBrg_StdGroups_castGL_symm_castGL__913081cd2211
import Theorems.hex_14.hex_e4.Thm_P2M_GlobalTheory_Mem_R3_RowDeco_gram_X__eq_one_bc71c893f492
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowStdGrp
open GlobalTheory.Mem.R3.RowAd GlobalTheory.Mem.R3.RowDeco GlobalTheory.Mem.R3.LiftBrg
namespace GlobalTheory.Mem.R3.RowStdGrp
theorem _root_.solution (X : Stages) {px : PreX X.B.toPre} (I : Col2.ColIn X.B px) (hI : I.Ok) :
    Function.Surjective (ptHom X I hI) := by
  intro x
  have hy : castGL (rank_X' X).symm x.1 ∈ Formalism.L2.DIV.UA X.toD7.sp.cm X.toD7.sp.X'.gram := by
    rw [gram_X'_eq_one X I hI]
    exact castGL_mem_UA_std _ _ _ x.2
  refine ⟨⟨finHom X.toD7.sp.X' (GlobalTheory.StdFrameExist.liftF X.toD7.sp.X' _ hy), _, rfl⟩, Subtype.ext ?_⟩
  rw [ptHom_val, ptE_eq_castGL]
  have e := GlobalTheory.StdFrameExist.finE_liftF X.toD7.sp.X' _ hy
  change castGL (rank_X' X) (finE X.toD7.sp.X' (GlobalTheory.StdFrameExist.liftF X.toD7.sp.X' _ hy)) = _
  rw [e, StdGroups.castGL_symm_castGL']
end GlobalTheory.Mem.R3.RowStdGrp
