-- Prove2me | solution 1 for PlancherelHookResolventSharp.inverse_square_bridge_step_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:09:28.934739+00:00
-- url     : https://prove2.me/submissions/5e3f8e0f-fd3a-4bf2-b5df-c94ef006d242

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (n m cn cnm1 cdiff : Int)
    (hdiff : cdiff = cn - cnm1)
    (habsorb : n * cdiff = m * cn) :
    (n + 1) * cn - n * cnm1 = (m + 1) * cn := by
  have h1 : n * (cn - cnm1) = m * cn := by rw [← hdiff]; exact habsorb
  rw [Int.mul_sub] at h1
  have h2 : (n + 1) * cn = n * cn + cn := by rw [Int.add_mul, Int.one_mul]
  have h3 : (m + 1) * cn = m * cn + cn := by rw [Int.add_mul, Int.one_mul]
  omega
