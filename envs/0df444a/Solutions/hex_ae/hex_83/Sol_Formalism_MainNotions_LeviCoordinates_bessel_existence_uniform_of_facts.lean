-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.bessel_existence_uniform_of_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:18.181462+00:00
-- url     : https://prove2.me/submissions/61dac891-ea57-4cc5-a081-94efb85af473

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_e1.hex_4a.Thm_Formalism_MainNotions_LeviCoordinates_bessel_existence_of_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (hS : ∀ (D : Formalism.BasicNotions.D7) (C : ℝ), FunctionalContinuityOrder D C → adm2 D → adm6 D → BesselExistenceFacts) : ClosedFormProjectorBound :=
  ⟨0, fun C _ D => bessel_existence_of_facts D C (hS D C)⟩
end Formalism.MainNotions.LeviCoordinates
