-- Prove2me | solution 1 for LateralTheory.E.LocDiagPf.LocDiag_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:47.88805+00:00
-- url     : https://prove2.me/submissions/828b0496-3afc-4010-98a8-6c3d77daa366

import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
import Definitions.hex_a7.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_LocDiagPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LocDiagPf
variable {S : Type} [CommRing S] (p : PrimeSpectrum S)
namespace LateralTheory.E.LocDiagPf
theorem _root_.solution : LateralTheory.E.ZarLocalPf.LocDiag := by
  intro S _ p
  refine ⟨Finset p.asIdeal.primeCompl, inferInstance, inferInstance, Dg p, Cc p,
    ⟨isColim p⟩, id, ∅, algebraMap S (Localization.Away (g p ∅)), ?_⟩
  intro k m
  refine ⟨g p k, g_mem p k, RingHom.id _, ?_⟩
  ext x
  exact tr_apply p (leOfHom m) x
end LateralTheory.E.LocDiagPf
