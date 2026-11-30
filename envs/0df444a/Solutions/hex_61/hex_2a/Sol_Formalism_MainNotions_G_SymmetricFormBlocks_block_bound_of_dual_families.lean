-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.block_bound_of_dual_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:44.301974+00:00
-- url     : https://prove2.me/submissions/64e6b7a2-c2aa-4979-9836-521bc4c32b24

import Definitions.hex_8e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemIntPolIff
import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
import Theorems.hex_67.hex_10.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_block_dual_family_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (hZ : BlockBoundIntegers C0 CE1 CE2 X) (hdim : RestBCdim C0 CE1 CE2 X) : BlockBoundUniformiser C0 CE1 CE2 X := by
  intro aTop hT aPlus hP b hk D hD
  obtain ⟨n, x, y, e, hx, hy, hxy, hmon, hrk⟩ := hZ aTop hT aPlus hP b hk D hD
  obtain ⟨L₂, hg, hn⟩ := block_dual_family_bound C0 CE1 CE2 X aTop aPlus b D n x y e hx hy hxy hmon
  exact ⟨L₂, hg, (hdim aTop hT aPlus hP b hk).trans (hrk.trans (Nat.add_le_add_right hn _))⟩
end Formalism.MainNotions.G.SymmetricFormBlocks
