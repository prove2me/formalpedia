-- Prove2me | solution 1 for PI.OrbBoundFW.eOrb_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:39.057593+00:00
-- url     : https://prove2.me/submissions/e1a2433a-cf04-4beb-84ec-e24f091d836e

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {X : Inst D L} {E : Ent D} (hS : Shape D L X E) (p : ℕ) (u : D.what₂.Word) {i : ℕ}
    (hi : i < D.R.m) (z : Pl D) (s : ZMod (nP D p)) :
    0 ≤ eOrb E p u i z s ∧ eOrb E p u i z s ≤ 4 * wOrb D p i z s := by
  unfold eOrb wOrb
  split_ifs with ht
  · exact hS.top u i hi _ ht
  · exact hS.low u i hi _ ht
end PI.OrbBoundFW
