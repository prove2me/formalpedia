-- Prove2me | solution 3 for QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:37.556387+00:00
-- url     : https://prove2.me/submissions/9b811f31-2366-4081-a864-cfb7a878795f

import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26TannerLocalRegularity
open Module
open BDL26FiniteAlternatingCore
open BDL26FiniteTannerSquare
universe u
theorem solution :
    Fintype.card (QStarEdge baseTannerSquarePresentation (0 : BaseQubit)) = 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold BaseQubit; first | rfl | omega | ring | norm_num | simp_all | grind)
