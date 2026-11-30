-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.dC_mn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:20:40.687038+00:00
-- url     : https://prove2.me/submissions/01ffb619-9b85-4a63-abe5-6b1309ca4379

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
theorem _root_.solution (S : Subgroup G) {Y : Type} {m : ℕ} (F : Quotient (QuotientGroup.rightRel S) → (Fin (m + 1) → Y) → ℝ) :
    dC (fun y => mn S fun c => F c y) = fun y => mn S fun c => dC (F c) y := by
  funext y
  by_cases h : S.index = 0
  · simp [dC, mn_zero h]
  · haveI := fin_of_ne h
    letI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
    simp only [dC, mn_fin, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    ring
end PositivityTheory.KB.JoinReconstruction
