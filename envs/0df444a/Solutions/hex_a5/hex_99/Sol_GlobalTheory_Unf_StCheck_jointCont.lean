-- Prove2me | solution 1 for GlobalTheory.Unf.StCheck.jointCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:59:26.168326+00:00
-- url     : https://prove2.me/submissions/01fac2a7-33cd-4dd9-85b3-ed1bbe315947

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LinkSimil
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_db.hex_6a.Thm_GlobalTheory_ThetaJointCont_continuous_om_oriented


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.StCheck
open GlobalTheory.Size (posSp)
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Unf.StCheck
theorem _root_.solution (D : D7) : JointCont D := fun _ _ _ _ _ _ h _ hf => GlobalTheory.ThetaJointCont.continuous_om_oriented h hf
end GlobalTheory.Unf.StCheck
