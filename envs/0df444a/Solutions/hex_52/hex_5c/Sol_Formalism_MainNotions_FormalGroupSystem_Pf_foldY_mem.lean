-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.foldY_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:10:29.021968+00:00
-- url     : https://prove2.me/submissions/5e7347fe-c3af-4a08-b1cf-914494bce292

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_84.hex_d9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_foldY_nil
import Theorems.hex_3b.hex_c3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_foldY_cons
import Theorems.hex_b9.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_iter_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (G : GAtP p) (B : Submodule G.O G.Fn) (hB : ∀ v, ∀ F ∈ B, G.yv v F ∈ B) (m : ℕ)
    (l : List (Fin G.P.nV)) : ∀ x ∈ B, foldY G m l x ∈ B := by
  induction l with
  | nil => intro x hx; rw [foldY_nil]; exact hx
  | cons v l ih =>
    intro x hx
    rw [foldY_cons]
    exact iter_mem G B hB v m _ (ih x hx)
end Formalism.MainNotions.FormalGroupSystem.Pf
