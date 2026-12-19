-- Prove2me | solution 1 for UpperTheory.Mem.GeoExt.exists_reference_characters_over_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:46:02.774687+00:00
-- url     : https://prove2.me/submissions/9cd8aab5-5eef-4693-b8b1-fce23a93a121

import Mathlib
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCharactersAgreeOverEnlargedBase
import Definitions.hex_ba.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsJEnl
import Definitions.hex_4a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChiROfEnlarged
import Definitions.hex_f9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoreBaseFramesEqModelFramesEnlargedCoefficientBa
import Definitions.hex_01.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseReadingZeroWithoutEvaluationProperty
import Definitions.hex_69.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KapMoved
import Definitions.hex_28.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KsFormBaseChangeCrd
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapEqOtoLLEOOfPin
import Definitions.hex_79.hex_b8.Def_Development_AutomorphicArithmetic_UnitTensorPairings_ExtVecPairingIndepOfBaseSamePre
import Definitions.hex_49.hex_a1.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspEvalPropertyIndepOfBaseSamePre
import Definitions.hex_d7.hex_3d.Def_Development_AutomorphicArithmetic_UnitTensorPairings_LocalCuspNormsIndepOfBaseSamePre
import Definitions.hex_01.hex_46.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspCoreDatumTransportOfSamePre
import Definitions.hex_dc.hex_73.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspFormCoordsIdentificationOfSamePre
import Definitions.hex_78.hex_ac.Def_Development_AutomorphicArithmetic_UnitTensorPairings_PointEquivFamilyTransportOfSamePre
import Definitions.hex_e1.hex_83.Def_Development_AutomorphicArithmetic_SemilinearForms_GeoExtFW
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_d2.hex_24.Thm_GlobalTheory_Mem_R3_Rw_GeoTies_ModelSame_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Mult GlobalTheory.RealGeo
set_option maxHeartbeats 4000000
open UpperTheory UpperTheory.Mem UpperTheory.Mem.GeoExt
namespace UpperTheory.Mem.GeoExt
theorem _root_.solution {B B' : Base} {C : Cols B} {C' : Cols B'} {a : Late B C} {a' : Late B' C'} (hP : B'.toPre = B.toPre)
    (m : ℕ → ((AE a.D)ˣ →* Circle)) : ∃ m' : ℕ → ((AE a'.D)ˣ →* Circle), HEq m' m ∧ ∀ j, HEq (m' j) (m j) := by
  rcases B' with ⟨P'⟩
  change P' = B.toPre at hP
  subst hP
  exact ⟨(by with_unfolding_all exact (m :)), (by with_unfolding_all exact ((HEq.refl m) :)), fun j => (by with_unfolding_all exact ((HEq.refl (m j)) :))⟩
end UpperTheory.Mem.GeoExt
