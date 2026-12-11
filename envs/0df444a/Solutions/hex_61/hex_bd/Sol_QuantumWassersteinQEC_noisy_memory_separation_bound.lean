-- Prove2me | solution 1 for QuantumWassersteinQEC.noisy_memory_separation_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:49:28.852969+00:00
-- url     : https://prove2.me/submissions/92195613-22e0-4d69-9053-7f3f83f62e49

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (delta w_out d_rho d_sig E : Int)
    (h_tri : delta ≤ d_rho + w_out + d_sig)
    (h_r : d_rho ≤ E) (h_s : d_sig ≤ E) :
    delta - 2 * E ≤ w_out := by
  omega
