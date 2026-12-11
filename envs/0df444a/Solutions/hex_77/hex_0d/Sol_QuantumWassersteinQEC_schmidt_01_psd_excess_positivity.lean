-- Prove2me | solution 1 for QuantumWassersteinQEC.schmidt_01_psd_excess_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:52:24.149887+00:00
-- url     : https://prove2.me/submissions/9eeb3ec8-9272-463f-8437-309cf6e5b18f

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (p0 p1 : Int) :
    (p0 * p0 + 6 * p0 * p1 + p1 * p1) *
    (p0 * p0 + 3 * p0 * p1 + p1 * p1) *
    (p0 * p0 + 3 * p0 * p1 + p1 * p1) -
    (p0 * p0 * p0 + 6 * p0 * p0 * p1 + 6 * p0 * p1 * p1 + p1 * p1 * p1) *
    (p0 * p0 * p0 + 6 * p0 * p0 * p1 + 6 * p0 * p1 * p1 + p1 * p1 * p1) =
    4 * p0 * p0 * p0 * p1 * p1 * p1 := by
  grind
