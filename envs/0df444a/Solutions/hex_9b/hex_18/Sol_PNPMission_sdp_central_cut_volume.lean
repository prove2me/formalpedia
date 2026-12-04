-- Prove2me | solution 1 for PNPMission.sdp_central_cut_volume
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:53.224169+00:00
-- url     : https://prove2.me/submissions/acd409b2-8bf6-45a1-ae8d-d6166ed4b592

import Definitions.hex_69.hex_2b.Def_PNPMission_SDP_EllipsoidMethod
open Matrix MeasureTheory PNPMission.Ellipsoid

theorem solution {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ)
    (hg : a ᵥ* L ≠ 0) :
    volume (ell (nextCenter k c a L) (nextMatrix k a L)) ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * ((k : ℝ) + 1)))) * volume (ell c L) :=
  PNPMission.Ellipsoid.volume_next hk c a L hg
