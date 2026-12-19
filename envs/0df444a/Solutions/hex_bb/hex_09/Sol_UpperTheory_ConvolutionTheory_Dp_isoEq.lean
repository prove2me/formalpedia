-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Dp.isoEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:56:41.499637+00:00
-- url     : https://prove2.me/submissions/7d3f1acd-13e7-42cf-a017-22352299adb7

import Definitions.hex_22.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PMultC
import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_bc.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_IsoEq
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ee.hex_dd.Thm_UpperTheory_V_Af_cuspMultOneGL
import Theorems.hex_a0.hex_e0.Thm_UpperTheory_V_Cm_iso_iff
import Theorems.hex_2e.hex_59.Thm_UpperTheory_V_Cm_mk_eq_mk_iff
import Theorems.hex_12.hex_65.Thm_UpperTheory_V_mk_eq_mk_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dp
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.Dp.IsoEq := by
  intro E _ _ _ n π π'
  constructor
  · intro h
    exact GlobalTheory.CuspRep.CuspSub.ext (UpperTheory.V.Af.cuspMultOneGL E n π π' ((Cm.mk_eq_mk_iff π π').2 ((Cm.iso_iff π π').1 h)))
  · rintro rfl
    exact (Cm.iso_iff π π).2 ((Cm.mk_eq_mk_iff π π).1 rfl)
end UpperTheory.ConvolutionTheory.Dp
