-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.Sig.mk_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:48:37.481165+00:00
-- url     : https://prove2.me/submissions/1564e13f-967c-4e37-b04d-3d7668026919

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6f.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_PosMkIff
import Theorems.hex_4b.hex_53.Thm_PositivityTheory_RgGu_NR_Sig_mk_apply
import Theorems.hex_e7.hex_78.Thm_PositivityTheory_RgGu_NR_Sig_expand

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
namespace PositivityTheory.RgGu.NR.Sig
theorem _root_.solution (B : Sq W) : mk (gram B) = B := by
  ext v w
  rw [mk_apply, expand]
end PositivityTheory.RgGu.NR.Sig
