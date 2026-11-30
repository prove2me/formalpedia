-- Prove2me | solution 1 for GlobalTheory.CuspCharLattice.isLattice_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:56:19.101932+00:00
-- url     : https://prove2.me/submissions/0e5606c1-5a77-469b-a440-f4c09eecdfc6

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
import Theorems.hex_c6.hex_75.Thm_GlobalTheory_CuspCharLattice_exists_smul_mem
import Theorems.hex_44.hex_e6.Thm_GlobalTheory_CuspCharLattice_isLattice_dualZ_idealMul
import Theorems.hex_c9.hex_a7.Thm_GlobalTheory_CuspCharLattice_host_AA_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open GlobalTheory GlobalTheory.CuspCharLattice
variable {R : Ranks} {H : Host R} {n : ℕ}
namespace GlobalTheory.CuspCharLattice
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (j : GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.Lift D.R) (c : GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom D j),
    Submodule.IsLattice D.host.E c.X := by
  intro D j c
  letI := D.host.cmStar
  have hl := c.lat_lat
  refine isLattice_dualZ_idealMul _ (host_AA_ne_zero D.host) c.N ?_ fun v => ?_
  · refine Submodule.fg_of_fg_map_injective (c.frame.restrictScalars (𝓞 D.host.E)) c.frame_inj ?_
    exact Submodule.FG.of_le hl.fg (Submodule.map_comap_le _ _)
  · obtain ⟨d, hd, h⟩ := exists_smul_mem (M := c.lat) (x := c.frame v) (by rw [hl.span_eq_top]; trivial)
    refine ⟨d, hd, ?_⟩
    change (c.frame.restrictScalars (𝓞 D.host.E)) (d • v) ∈ c.lat
    rw [map_smul]
    exact h
end GlobalTheory.CuspCharLattice
