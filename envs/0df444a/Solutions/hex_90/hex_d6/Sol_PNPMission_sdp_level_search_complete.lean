-- Prove2me | solution 1 for PNPMission.sdp_level_search_complete
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:56.362339+00:00
-- url     : https://prove2.me/submissions/392b3621-c56f-4094-8d47-a7998560b5ac

import Definitions.hex_f9.hex_e0.Def_PNPMission_SDP_EllipsoidGlobalLevel
open Matrix MeasureTheory PNP.Gadget PNP.Semantics PNPMission.RationalPsd PNPMission.Ellipsoid PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

theorem solution {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hm : 0 < m) (hd : ∀ i, Distinct (Ψ i)) (t : ℚ)
    (ht : t ≤ (1+1/400000:ℚ)*(m:ℚ))
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (hval : t+levelEta m ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ) :
    ∃ V, levelSearch Ψ t (levelFuel m) (initialEllipsoid (3*m*(3*m)) (levelOuter m)) = some V :=
  PNPMission.BHPZLink.SdpRepair.globalLevel_complete Ψ hm hd t ht U hU hval
