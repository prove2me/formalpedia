-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.natCast_pow_sub_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:42.708217+00:00
-- url     : https://prove2.me/submissions/bf7d8555-9a96-4ed6-84f7-53aa472d7f60

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    ((p ^ n - 1 : ℕ) : 𝓀[L]) ≠ 0 := by
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  rw [Nat.cast_sub hpn, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn.ne', Nat.cast_one, zero_sub]
  exact neg_ne_zero.2 one_ne_zero
end GroundTheory.PAdicHodge.EigenWitt
