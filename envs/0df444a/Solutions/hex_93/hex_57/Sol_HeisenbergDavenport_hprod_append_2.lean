-- Prove2me | solution 2 for HeisenbergDavenport.hprod_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:07:24.642676+00:00
-- url     : https://prove2.me/submissions/9f6417db-00f6-4937-b779-ccf43d5b4f7a

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_ab.hex_db.Thm_HeisenbergDavenport_areaSum_append
import Theorems.hex_2a.hex_74.Thm_HeisenbergDavenport_centralSum_append
import Theorems.hex_2a.hex_c7.Thm_HeisenbergDavenport_hprod_eq_area
import Theorems.hex_9f.hex_47.Thm_HeisenbergDavenport_vecXSum_append
import Theorems.hex_88.hex_53.Thm_HeisenbergDavenport_vecYSum_append

open HeisenbergDavenport

theorem solution (k : Nat) (l1 l2 : List HElem) :
    hprod k (l1 ++ l2) = hmul k (hprod k l1) (hprod k l2) := by
  rw [hprod_eq_area, hprod_eq_area, hprod_eq_area]
  unfold hmul det2
  rw [vecXSum_append, vecYSum_append, centralSum_append, areaSum_append]
  simp only [Int.mul_add, HElem.mk.injEq, true_and]
  omega
