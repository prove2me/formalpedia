-- Prove2me | solution 1 for P2M_GlobalTheory_KZ_LevelOneFrac_isConnected_Hs__1f38412f236c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:28:17.836136+00:00
-- url     : https://prove2.me/submissions/c7010516-ca64-4aad-982c-35f90d0c1532

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution : IsConnected Hs :=
  ⟨⟨Complex.I, by simp [Hs]⟩, (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected⟩
end GlobalTheory.KZ.LevelOneFrac
