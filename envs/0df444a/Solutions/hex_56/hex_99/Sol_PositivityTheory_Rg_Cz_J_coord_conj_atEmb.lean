-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.coord_conj_atEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:15:00.37789+00:00
-- url     : https://prove2.me/submissions/80883cb3-9fce-4706-84f1-7b19c794c0d4

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_CoordConjAtEmb
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_2e.hex_fb.Thm_GlobalTheory_CuspRep_atEmb_conj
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
theorem _root_.solution [IsTotallyComplex E] (τ : E →+* ℂ) (z : ℂ) :
    coord (ComplexEmbedding.conjugate τ) (atEmb τ z) = starRingEnd ℂ z := by
  have : atEmb τ z = atEmb (ComplexEmbedding.conjugate τ) (starRingEnd ℂ z) := by
    rw [atEmb_conj, Complex.conj_conj]
  rw [this, coord_atEmb]
end PositivityTheory.Rg.Cz.J
