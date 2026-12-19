-- Prove2me | solution 1 for GlobalTheory.Svd.modelsAt_of_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:27:02.372116+00:00
-- url     : https://prove2.me/submissions/9d5db5e9-a349-45e2-b548-1900674be000

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_ee.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroTrivialStabilisersTrueColumns
import Definitions.hex_9d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLocalModelsOfSplitUnramifiedJointsStatement
import Definitions.hex_7a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointsAtAllStd
import Definitions.hex_04.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TuplesHaveLocalModelsOfStandardColumnObjects
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_82.hex_17.Thm_GlobalTheory_Pdv_stepZero_trivial_stabilisers_trueColumns
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_98.hex_b9.Thm_GlobalTheory_Svd_jointsAt_all_std
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_T_thetaLocalModels_of_splitUnramified_joints
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Svd
namespace GlobalTheory.Svd
theorem _root_.solution : GlobalTheory.TwV.Lt.AdmAtEnt2 → GlobalTheory.TwV.Lt.CurveEx → ∀ (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)), Part w Z (ofObj O) → ModelsAt (w.D Z) O := by
  intro hA hC B f T w Z O hP hL hk
  obtain ⟨⟨t, hJ⟩, he⟩ := GlobalTheory.Svd.jointsAt_all_std B f T w Z O hP hL
  have hS : OrbitPlaces.Stab0 (w.D Z) := GlobalTheory.Pdv.stepZero_trivial_stabilisers_trueColumns w.I w.ok w.pins w.l Z O.ex.lev
  exact GlobalTheory.T.thetaLocalModels_of_splitUnramified_joints hA hC t (fun μ _ => hJ μ) he hS hk
end GlobalTheory.Svd
