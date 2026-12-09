-- Prove2me | solution 1 for MatrixFormsSNFCore.t15_coprime_mod_q1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:28:10.769267+00:00
-- url     : https://prove2.me/submissions/0d522897-83a2-4bf6-9439-3b767a95682c

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution (q k : Int) :
    ((q - 1) * k + 1) - k * (q - 1) = 1 := by
  rw [Int.mul_comm k (q - 1)]
  omega
