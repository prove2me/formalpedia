-- Prove2me | solution 1 for Airr_9NSB7N.anisotropic_temporal_mass_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:05:50.800117+00:00
-- url     : https://prove2.me/submissions/4f20b783-3ede-4e7b-8402-1195469b1f3e

import Theorems.hex_76.hex_e5.Thm_Airr_9NSB7N_my_mul_add_right

open Airr_9NSB7N

theorem solution (s t c D : Nat) (h : (s + t) * c < D) :
    t * c + s * c < D := by
  have h1 : (s + t) * c = s * c + t * c := my_mul_add_right s t c
  have h2 : s * c + t * c = t * c + s * c := Nat.add_comm (s * c) (t * c)
  exact Eq.subst (motive := fun z => z < D) (Eq.trans h1 h2) h
