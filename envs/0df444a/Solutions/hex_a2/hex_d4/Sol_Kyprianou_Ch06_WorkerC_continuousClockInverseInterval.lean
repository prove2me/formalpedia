-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousClockInverseInterval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:32:04.274366+00:00
-- url     : https://prove2.me/submissions/0967a60a-dd8b-4f3c-924a-26128fe02383

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- A finite strict inverse of a continuous monotone clock cuts the
chronological domain exactly at the corresponding level. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (s u : NNReal)
    (hu : inverseLocalTime L s w = (u : WithTop NNReal)) :
    {t | s < L t w} = Ioi u := by
  have hlu := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hm hc h0 s u hu).1
  ext t
  change s < L t w ↔ u < t
  constructor
  · intro ht
    by_contra! h
    exact (not_lt_of_ge (hlu ▸ hm h)) ht
  · intro ht
    by_contra! hn
    have h : (t : WithTop NNReal) ≤ inverseLocalTime L s w := by
      apply le_sInf
      rintro _ ⟨x,hx,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hxt =>
        (not_lt_of_ge ((hm hxt.le).trans hn)) hx))
    rw [hu] at h
    exact (not_le_of_gt ht) (WithTop.coe_le_coe.mp h)
