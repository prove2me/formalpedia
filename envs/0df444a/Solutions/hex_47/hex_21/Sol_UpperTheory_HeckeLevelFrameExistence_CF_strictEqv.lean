-- Prove2me | solution 1 for UpperTheory.HeckeLevelFrameExistence.CF.strictEqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:05:27.006727+00:00
-- url     : https://prove2.me/submissions/bd91e71d-5b15-4293-a1bc-60a5483d1745

import Definitions.hex_8e.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_FinStrictHolds
import Definitions.hex_ec.hex_06.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_StrictCommon
import Theorems.hex_39.hex_d5.Thm_UpperTheory_HeckeLevelFrameExistence_CF_strict_common
import Theorems.hex_fc.hex_13.Thm_UpperTheory_HeckeLevelFrameExistence_CF_strict_refl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.HeckeLevelFrameExistence UpperTheory.HeckeLevelFrameExistence.CF
open PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.CG
namespace UpperTheory.HeckeLevelFrameExistence.CF
theorem _root_.solution : StrictEqv := fun _ _ _ _ _ _ P' _ =>
  ⟨fun h => strict_common (strict_refl P') h, fun h h' => strict_common h (strict_common (strict_refl _) h')⟩
end UpperTheory.HeckeLevelFrameExistence.CF
