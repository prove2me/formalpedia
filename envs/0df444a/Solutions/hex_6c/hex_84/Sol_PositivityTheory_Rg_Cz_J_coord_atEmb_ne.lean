-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.coord_atEmb_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:48:32.238825+00:00
-- url     : https://prove2.me/submissions/f6d0a37c-2083-4d6a-bf6d-5c5b6981d135

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_CoordConjAtEmb
import Theorems.hex_de.hex_a3.Thm_GlobalTheory_CuspRep_atEmb_mul_of_ne
import Theorems.hex_a1.hex_a2.Thm_GlobalTheory_CuspRep_coord_atEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E]
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution {τ τ' : E →+* ℂ} (h : InfinitePlace.mk τ' ≠ InfinitePlace.mk τ) (z : ℂ) :
    coord τ' (atEmb τ z) = 0 := by
  have h0 := congrArg (coord τ') (atEmb_mul_of_ne h 1 z)
  rwa [map_mul, coord_atEmb, map_zero, one_mul] at h0
end PositivityTheory.Rg.Cz.J
