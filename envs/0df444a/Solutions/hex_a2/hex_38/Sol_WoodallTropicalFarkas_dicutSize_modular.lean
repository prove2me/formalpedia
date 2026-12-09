-- Prove2me | solution 1 for WoodallTropicalFarkas.dicutSize_modular
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:47:58.376602+00:00
-- url     : https://prove2.me/submissions/e3713fdb-fabf-4b6d-acbf-ec24030a874e

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau a1 b1 s1 a2 b2 s2 aU bU sU aI bI sI : Int)
    (ha : aU + aI = a1 + a2)
    (hb : bU + bI = b1 + b2)
    (hs : sU + sI = s1 + s2) :
    dicutSize tau aU bU sU + dicutSize tau aI bI sI =
    dicutSize tau a1 b1 s1 + dicutSize tau a2 b2 s2 := by
  unfold dicutSize
  have h1 : tau * (aU - bU) + tau * (aI - bI) = tau * (a1 - b1) + tau * (a2 - b2) := by
    have hdiff : (aU - bU) + (aI - bI) = (a1 - b1) + (a2 - b2) := by omega
    calc tau * (aU - bU) + tau * (aI - bI)
        = tau * ((aU - bU) + (aI - bI)) := by rw [Int.mul_add]
      _ = tau * ((a1 - b1) + (a2 - b2)) := by rw [hdiff]
      _ = tau * (a1 - b1) + tau * (a2 - b2) := by rw [Int.mul_add]
  omega
