-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.span_p_le_comap_galCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:31:21.687976+00:00
-- url     : https://prove2.me/submissions/09dfd459-676d-46e4-b476-94c68dfa89d0

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog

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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) : 𝔭 ≤ Ideal.comap (galCris σ) 𝔭 := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, galCris_natCast_p]
  exact Ideal.mem_span_singleton_self _
end GroundTheory.PAdicHodge.ACris
