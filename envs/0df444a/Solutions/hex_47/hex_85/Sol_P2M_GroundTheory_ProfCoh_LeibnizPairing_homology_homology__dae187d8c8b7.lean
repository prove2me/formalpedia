-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:13:30.784506+00:00
-- url     : https://prove2.me/submissions/707c95ac-22ab-4112-add5-69871b488df3

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.LeibnizPairing
variable {M N P : CochainComplex (ModuleCat.{u} k) ℕ} (μ : LeibnizPairing M N P)
namespace GroundTheory.ProfCoh.LeibnizPairing
theorem _root_.solution {r s n : ℕ} (h : r + s = n) (x : M.cycles r) (y : N.cycles s) :
    μ.homology h ((M.homologyπ r).hom x) ((N.homologyπ s).hom y) =
      (P.homologyπ n).hom (μ.cycles h x y) := by
  rw [homology, descHomologyNat_homologyπ, LinearMap.flip_apply, homologyPairing_homology_class]
end GroundTheory.ProfCoh.LeibnizPairing
