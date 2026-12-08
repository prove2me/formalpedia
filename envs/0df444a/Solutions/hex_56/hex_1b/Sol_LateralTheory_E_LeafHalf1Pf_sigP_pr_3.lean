-- Prove2me | solution 3 for LateralTheory.E.LeafHalf1Pf.sigP_pr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:51.025043+00:00
-- url     : https://prove2.me/submissions/716c673f-b98b-43d2-9652-5d9915479824

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
theorem solution (a b : ℕ) : sigP a b ≫ PGL.pr (a + b) = ofCatMap (pr1 a b) ≫ ofCatMap (blockNat a b) := by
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
  | (try unfold sigP; try unfold PGL.pr; try unfold ofCatMap; first | rfl | omega | ring | norm_num | simp_all | grind)
