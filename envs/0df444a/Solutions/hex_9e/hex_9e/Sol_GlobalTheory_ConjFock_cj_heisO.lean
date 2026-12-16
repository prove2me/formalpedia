-- Prove2me | solution 1 for GlobalTheory.ConjFock.cj_heisO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:02:37.09063+00:00
-- url     : https://prove2.me/submissions/23fb08ff-a5cb-4287-bb03-a573e31a10e1

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_34.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalKillsFockVacuumRealTranslatesStatement
import Definitions.hex_ea.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalVacuumIrreducibilityStatement
import Definitions.hex_ae.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCommutantPermutesFirstRowCosetVectorsStatement
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionNegPairPureTensorFock
import Definitions.hex_bc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockConjugatesSpanDepthData
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_ConjFock_cj_cj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_89.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_cj_cj
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_03.hex_51.Thm_GlobalTheory_CjNeg_theta_heis_neg
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_SumWCompare_cj_cj
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_ThetaLatIndex_cj_cj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.ConjFock
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger (cj)
namespace GlobalTheory.ConjFock
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} (w : WO S T)
    (f : WO (negSp S) T → ℂ) : (cj id (heisO ψ (negSp S) T w f) : WO S T → ℂ) = heisO ψ S T w (cj id f) := by
  have h := ((GlobalTheory.CjNeg.theta_heis_neg D ψ hψ S T).2 w (cj id f : WO S T → ℂ)).2
  rw [cj_cj] at h
  rw [h, cj_cj]
end GlobalTheory.ConjFock
