-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GenFinLocAH.cT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:48.437625+00:00
-- url     : https://prove2.me/submissions/7ecc5dbf-a802-425f-a59a-e656cde6f4a0

import Definitions.hex_0c.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocB
import Definitions.hex_42.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocC
import Theorems.hex_49.hex_02.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_map_nonsing_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {R : Type} [CommRing R] {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.GenFinLocAH
theorem _root_.solution (σ : R →+* R) (a : Matrix (Fin n) (Fin n) R) (ha : IsUnit a.det) :
    Formalism.UG.cT σ a⁻¹ = (Formalism.UG.cT σ a)⁻¹ := by
  unfold Formalism.UG.cT; rw [map_nonsing_inv σ a ha, transpose_nonsing_inv]
end PositivityTheory.Rg.Sw.Glob.GenFinLocAH
