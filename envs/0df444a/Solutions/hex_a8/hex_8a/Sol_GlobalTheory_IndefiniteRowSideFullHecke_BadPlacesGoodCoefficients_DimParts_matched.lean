-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BadPlacesGoodCoefficients.DimParts.matched
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:49.42046+00:00
-- url     : https://prove2.me/submissions/4d5830ea-f839-40a8-bf97-08b068b3c4e0

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Lev Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BadPlacesGoodCoefficients
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BadPlacesGoodCoefficients
namespace DimParts
theorem _root_.solution (h : DimParts) : DimPartsMatched := by
  intro D L hP θ hθ Pg hPg b hb φ om hom ψ hψ M₀ β₀ hβ₀ c
  obtain ⟨d, h0, hj⟩ := h D L hP θ hθ Pg hPg b hb φ om hom ψ hψ M₀ β₀ hβ₀ c
  exact ⟨d, h0, fun j h1 h2 M β hβ _ => hj j h1 h2 M β hβ trivial⟩
end DimParts
end GlobalTheory.IndefiniteRowSideFullHecke.BadPlacesGoodCoefficients
