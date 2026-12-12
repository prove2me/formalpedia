-- Prove2me | solution 1 for LiebMarcus.thm_lieb_12_equality_zeta2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:41:09.034367+00:00
-- url     : https://prove2.me/submissions/72e0b7e8-d90b-4190-90ec-9f19c5c02f1f

import Mathlib
import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (d e : Int) :
    let D := d * d
    let b1 : GInt := ⟨e * d, 0⟩
    let b2 : GInt := ⟨-(e * d), 0⟩
    let c : GInt := ⟨d * d - 2 * e * e, 0⟩
    let s := b1.normSq + b2.normSq
    let R := 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re
    let X := D * s + R
    D * X = s * s := by
  intro D b1 b2 c s R X
  simp only [D,X,R,s,b1,b2,c,GInt.mul,GInt.conj,GInt.normSq]
  ring
