-- Prove2me | solution 1 for QuantumMorphogenesis.T35_2D_isotropic_ring_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:19:01.421315+00:00
-- url     : https://prove2.me/submissions/380f0b85-a6ae-40d8-974b-164e6284850a

import Mathlib

theorem solution (kx ky : Int) :
    0 ≤ kx * kx + ky * ky := by nlinarith [mul_self_nonneg kx, mul_self_nonneg ky]
