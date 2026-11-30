-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.map_monicOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:34.657302+00:00
-- url     : https://prove2.me/submissions/87185126-b123-4d80-b03d-8f68429e628f

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d m : ℕ}
    (v : Fin d × Fin (m + 1) → R) :
    (monicOf v).map (mapRingHom f) = monicOf (fun x => f (v x)) := by
  simp [monicOf, Polynomial.map_sum]
end GlobalTheory.FactorCertificate
