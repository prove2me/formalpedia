-- Prove2me | solution 1 for PNPMission.sdp_compact_output_bits
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T13:32:03.122809+00:00
-- url     : https://prove2.me/submissions/c6a18d21-f534-4e61-8604-93a8deb5fdca

import Definitions.hex_a3.hex_98.Def_PNPMission_SDP_SdpOutputRounding
open Matrix PNP.Gadget PNP.Semantics PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

theorem solution {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    (matBits (compactSdp Ψ)).length ≤ (3*m)^2*(4*(Nat.digits 2 (m+1)).length+171) :=
  PNPMission.BHPZLink.SdpRepair.compactSdp_bits Ψ hd
