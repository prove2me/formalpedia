-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_geC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:37.62562+00:00
-- url     : https://prove2.me/submissions/2c97bc34-c19a-4e19-8890-1148aff5fb3b

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (Y : Pend X) {K' : Type} [Field K'] [Algebra Y.Kc K'] (R' : Subring K')
    (htr : ∀ x : Y.Kc, algebraMap Y.Kc K' x ∈ R' ↔ x ∈ Y.Oc) {x : Y.Kc} {g : ℝ}
    (h : ea_geR p R' (algebraMap Y.Kc K' x) g) : Y.geC x g := by
  intro a b hb hab
  have h1 := h a b hb hab
  rw [← (htr _)]
  rwa [map_mul, map_pow, map_zpow₀, map_natCast]
end Formalism.MainNotions.FormalGroupSystem.Pf
