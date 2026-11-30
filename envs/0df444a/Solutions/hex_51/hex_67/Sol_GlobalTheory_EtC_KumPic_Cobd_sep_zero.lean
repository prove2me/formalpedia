-- Prove2me | solution 1 for GlobalTheory.EtC.KumPic.Cobd.sep_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T01:28:57.021354+00:00
-- url     : https://prove2.me/submissions/03e4423f-b977-4f27-95ca-76d3d7056534

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwZ
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_a5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerCocycleSubChernClassCoboundary
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_EtC_KumPic_Cobd_res_zero
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_EtC_ClsSpec_res_zero
import Theorems.hex_83.hex_b3.Thm_GlobalTheory_EtC_TwMulInj_res_zero
import Theorems.hex_82.hex_74.Thm_GlobalTheory_T_etaleSheafSections_ext_and_glue
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_TwSec_res_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KumPic
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumPic GlobalTheory.EtC.KumPic.Cobd
namespace GlobalTheory.EtC.KumPic.Cobd
theorem _root_.solution {F : Shv ℤ} {U : Scheme.{0}} (s : Sec F U) (h : Loc U fun _ g => Sec.res g s = 0) : s = 0 := by
  refine (GlobalTheory.T.etaleSheafSections_ext_and_glue ℤ F U).1 s 0 ?_
  obtain ⟨S, hS, hP⟩ := h
  exact ⟨S, hS, fun V g hg => (hP V g hg).trans (res_zero g).symm⟩
end GlobalTheory.EtC.KumPic.Cobd
