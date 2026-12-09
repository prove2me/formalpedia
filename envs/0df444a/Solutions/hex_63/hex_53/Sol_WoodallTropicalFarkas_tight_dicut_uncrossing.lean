-- Prove2me | solution 1 for WoodallTropicalFarkas.tight_dicut_uncrossing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:48:31.79397+00:00
-- url     : https://prove2.me/submissions/4c69e455-a61c-411c-9cc6-fd8394d7f8d3

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ
import Theorems.hex_a2.hex_38.Thm_WoodallTropicalFarkas_dicutSize_modular

open WoodallTropicalFarkas

theorem solution (tau a1 b1 s1 a2 b2 s2 aU bU sU aI bI sI : Int)
    (ha : aU + aI = a1 + a2) (hb : bU + bI = b1 + b2) (hs : sU + sI = s1 + s2)
    (ht1 : dicutSize tau a1 b1 s1 = tau)
    (ht2 : dicutSize tau a2 b2 s2 = tau)
    (hU : dicutSize tau aU bU sU >= tau)
    (hI : dicutSize tau aI bI sI >= tau) :
    dicutSize tau aU bU sU = tau /\ dicutSize tau aI bI sI = tau := by
  have hmod := dicutSize_modular tau a1 b1 s1 a2 b2 s2 aU bU sU aI bI sI ha hb hs
  constructor <;> omega
