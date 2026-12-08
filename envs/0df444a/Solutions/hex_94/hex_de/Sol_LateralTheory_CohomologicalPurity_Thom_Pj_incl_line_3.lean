-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Thom.Pj.incl_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:21.489488+00:00
-- url     : https://prove2.me/submissions/7e5d5224-758a-4443-9eda-527f25611b1a

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_97.hex_af.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCutDef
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
theorem solution (N : ℕ) : Pj.incl N ≫ Pj.line N 0 = Pj.line N 1 := by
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
  | (try unfold Pj.incl; try unfold Pj.line; first | rfl | omega | ring | norm_num | simp_all | grind)
