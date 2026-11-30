-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.mn_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:19:36.296141+00:00
-- url     : https://prove2.me/submissions/e6629f31-7d85-4876-885b-9595180c4599

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Theorems.hex_22.hex_cf.Thm_PositivityTheory_KB_JoinReconstruction_fin_of_ne
import Theorems.hex_93.hex_de.Thm_PositivityTheory_KB_JoinReconstruction_mn_zero
import Theorems.hex_fc.hex_b1.Thm_PositivityTheory_KB_JoinReconstruction_mn_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {G : Type} [Group G]
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution (S : Subgroup G) {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    {F : Type} [FunLike F E E'] [LinearMapClass F ℝ E E'] (ℓ : F)
    (e : Quotient (QuotientGroup.rightRel S) → E) : ℓ (mn S e) = mn S fun c => ℓ (e c) := by
  by_cases h : S.index = 0
  · rw [mn_zero h, mn_zero h, map_zero]
  · haveI := fin_of_ne h
    letI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
    rw [mn_fin, mn_fin, map_smul, map_sum]
end PositivityTheory.KB.JoinReconstruction
