-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SideCopy.SameFrame.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:54:53.423665+00:00
-- url     : https://prove2.me/submissions/cd3e2e4b-ab30-4593-b812-22942493655d

import Mathlib
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingSpecNormalisedCharacterEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.HeightCounting GlobalTheory.TwInputs.Move
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SideCopy
namespace GlobalTheory.HeightCounting.SideCopy
namespace SameFrame
theorem _root_.solution {D : D7} (cf : CharFrame D) : SameFrame cf cf := ⟨.rfl, .rfl, .rfl, .rfl⟩
end SameFrame
end GlobalTheory.HeightCounting.SideCopy
