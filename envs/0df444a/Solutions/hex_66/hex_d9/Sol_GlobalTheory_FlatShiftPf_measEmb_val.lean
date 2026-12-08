-- Prove2me | solution 1 for GlobalTheory.FlatShiftPf.measEmb_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:04:24.745891+00:00
-- url     : https://prove2.me/submissions/42eae6ad-487a-4ff9-9e8b-0ac6daecb893

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_8e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarAdelicUpperUnitriangularEntryTranslateInvariStatement
import Definitions.hex_c4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsHeisenbergTranslationLaw
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_UnitU_isClosedEmbedding_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FlatShiftPf
variable {D : D7}
namespace GlobalTheory.FlatShiftPf
theorem _root_.solution (ρ : ℕ) : MeasurableEmbedding (fun u : UX D ρ => u.1.1) := by
  haveI : BorelSpace (UX D ρ) := ⟨rfl⟩
  haveI : BorelSpace (Mx D ρ ρ) := ⟨rfl⟩
  exact (GlobalTheory.UnitU.isClosedEmbedding_val D ρ).measurableEmbedding
end GlobalTheory.FlatShiftPf
