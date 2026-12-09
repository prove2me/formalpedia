-- Prove2me | solution 1 for GaussianSymplecticCore.ipow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:35:58.794755+00:00
-- url     : https://prove2.me/submissions/64984cf2-6f0c-41e6-bd7a-b3c9f1f9abaa

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem solution {x : Int} (hx : 0 < x) (d : Nat) : 0 < ipow x d := by
  induction d with
  | zero => unfold ipow; omega
  | succ d ih => unfold ipow; exact Int.mul_pos hx ih
