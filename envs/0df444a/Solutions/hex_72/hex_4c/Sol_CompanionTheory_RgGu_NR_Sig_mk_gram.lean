-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.Sig.mk_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:07:47.949134+00:00
-- url     : https://prove2.me/submissions/b520e6de-4b52-468d-9e26-7e6f9f8d77c4

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2a.hex_3f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_PosMkIff
import Theorems.hex_d4.hex_f8.Thm_CompanionTheory_RgGu_NR_Sig_mk_apply
import Theorems.hex_91.hex_0d.Thm_CompanionTheory_RgGu_NR_Sig_expand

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
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
namespace CompanionTheory.RgGu.NR.Sig
theorem _root_.solution (B : Sq W) : mk (gram B) = B := by
  ext v w
  rw [mk_apply, expand]
end CompanionTheory.RgGu.NR.Sig
