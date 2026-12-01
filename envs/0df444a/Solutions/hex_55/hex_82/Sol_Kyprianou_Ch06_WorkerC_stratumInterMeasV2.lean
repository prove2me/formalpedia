-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.stratumInterMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:44:38.073817+00:00
-- url     : https://prove2.me/submissions/b60f1a83-1f63-40f0-91a0-9b716a3e5c0a

import Mathlib
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (s t : Set Omega) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ t) := by
  exact hs.inter ht
