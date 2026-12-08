-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Thom.GeoPf.vec_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:26:05.663435+00:00
-- url     : https://prove2.me/submissions/021b904b-7490-46e8-9f7c-4b6789bed550

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf
theorem solution {N k : ℕ} {Z Y X : Scheme.{0}} (g : Z ⟶ Y) (f : Y ⟶ X) (v : Vec N k X) :
    (Vec.map N k (g ≫ f)).obj v = (Vec.map N k g).obj ((Vec.map N k f).obj v) := by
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
  | (try unfold Vec.map; try unfold obj; first | rfl | omega | ring | norm_num | simp_all | grind)
