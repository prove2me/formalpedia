-- Prove2me | solution 1 for N4Code.dOp2_eq_min_of_htrue_hfalse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:27:58.529536+00:00
-- url     : https://prove2.me/submissions/3ced34f7-0057-4eb2-8d3f-fc03c96660fe

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Theorems.hex_a7.hex_7c.Thm_N4Code_dRow12_flip2_sub_two
import Theorems.hex_e3.hex_bb.Thm_N4Code_dRow03_flip2_eq_ne

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t₁ t₂ : Fin n) (htne : t₁ ≠ t₂)
    (h1 : C t₁ = col1) (h7 : C t₂ = col7) (y : Word n)
    (hy1 : y t₁ = true) (hy2 : y t₂ = false) :
    dOp2 C t₁ t₂ y = min (dRow C 0 y) (min (dRow C 1 y - 2) (dRow C 3 y)) := by
  have h03 := dRow03_flip2_eq_ne C t₁ t₂ htne h1 h7 y (by simp [hy1, hy2])
  have h12 := dRow12_flip2_sub_two C t₁ t₂ htne h1 h7 y hy1 hy2
  unfold dOp2 dO
  change min (dRow C 0 (flipTwoBits t₁ t₂ y))
      (min (dRow C 1 (flipTwoBits t₁ t₂ y)) (dRow C 3 (flipTwoBits t₁ t₂ y))) =
    min (dRow C 0 y) (min (dRow C 1 y - 2) (dRow C 3 y))
  rw [h03.1, h03.2]
  have hd1 : dRow C 1 (flipTwoBits t₁ t₂ y) = dRow C 1 y - 2 := by omega
  rw [hd1]
end N4Code
