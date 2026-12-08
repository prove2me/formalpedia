-- Prove2me | solution 3 for LateralTheory.E.D2.ChernPf.cast_rfl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:23.508574+00:00
-- url     : https://prove2.me/submissions/8b541c70-8150-44e2-95ee-06fb94ba227c

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_1c.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafChernPf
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
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.ChernPf
theorem solution {q : ℕ} {E : Spc} {n i : ℤ} (x : Ht q E n i) (h1 : n = n) (h2 : i = i) : x.cast h1 h2 = x := by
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
  | (try unfold x.cast; first | rfl | omega | ring | norm_num | simp_all | grind)
