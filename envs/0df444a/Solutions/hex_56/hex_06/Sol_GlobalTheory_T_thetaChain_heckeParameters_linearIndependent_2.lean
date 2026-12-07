-- Prove2me | solution 2 for GlobalTheory.T.thetaChain_heckeParameters_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:23:55.191742+00:00
-- url     : https://prove2.me/submissions/61d4a289-be5c-4eb5-8952-9d0f768dafd0

import Mathlib
import Definitions.hex_d7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainHeckeParametersLinearIndependent
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_dc.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainHeckeParametersLinearIndependentStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_ChainOnto_parIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, ParIndep D := by
  first | exact @GlobalTheory.ChainOnto.parIndep | exact GlobalTheory.ChainOnto.parIndep | (intros; apply GlobalTheory.ChainOnto.parIndep <;> assumption)
end _root_.GlobalTheory.T
