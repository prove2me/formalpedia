-- Prove2me | solution 3 for PositivityTheory.RgGu.NR.Sig.gram_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:53:55.018484+00:00
-- url     : https://prove2.me/submissions/a3082e70-032e-489d-bad3-471e80265b45

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6f.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_PosMkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
theorem solution (c : ℂ) (B : Sq W) : gram (c • B) = c • gram B := by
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
  | (try unfold gram; first | rfl | ring | abel | norm_num | simp_all | grind)
