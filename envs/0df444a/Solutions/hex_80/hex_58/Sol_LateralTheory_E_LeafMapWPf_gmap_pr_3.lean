-- Prove2me | solution 3 for LateralTheory.E.LeafMapWPf.gmap_pr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:17.79982+00:00
-- url     : https://prove2.me/submissions/ee3ddf4b-ae08-4ead-a6e8-632122e0c808

import Definitions.hex_a9.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing
import Definitions.hex_10.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapWPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf LateralTheory.E.HalfDegreeVanishing
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapWPf
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))
theorem solution : gmap V W ≫ PGL.pr b = f2 V W ≫ PB.pr _ ≫ W := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold gmap; try unfold PGL.pr; try unfold PB.pr; first | rfl | ring | abel | norm_num | simp_all | grind)
