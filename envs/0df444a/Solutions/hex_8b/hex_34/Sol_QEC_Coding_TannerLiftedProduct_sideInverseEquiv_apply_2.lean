-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.sideInverseEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.161197+00:00
-- url     : https://prove2.me/submissions/1f95cb4d-3d99-47fc-aee2-ef7963798a2d

import Mathlib
import Definitions.hex_4a.hex_fe.Def_QEC_Coding_ExpanderCodes_TannerLabelledEdges
import Definitions.hex_2a.hex_c2.Def_QEC_Coding_ExpanderCodes_SmallSetExpansionSquare
import Definitions.hex_9c.hex_f4.Def_QEC_Coding_ExpanderCodes_TannerGraphExpansion
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe v
variable {G W : Type v}
variable [Group G] [Fintype G] [DecidableEq G]
variable [Fintype W] [DecidableEq W]
omit [Fintype G] [DecidableEq G]
theorem solution (x : Fin 2 × G) :
    sideInverseEquiv x = (oppositeSide x.1, x.2⁻¹) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold sideInverseEquiv; try unfold oppositeSide; first | rfl | simp_all | ring | omega | grind | aesop)
