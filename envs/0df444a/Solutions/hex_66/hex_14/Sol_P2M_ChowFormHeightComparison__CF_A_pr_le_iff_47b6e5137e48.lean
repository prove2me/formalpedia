-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_pr_le_iff_47b6e5137e48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:32:47.101635+00:00
-- url     : https://prove2.me/submissions/b1d81f69-5dd6-48f7-adea-fe3adc98f5a0

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
import Theorems.hex_b3.hex_84.Thm_P2M_ChowFormHeightComparison__CF_A_pr_mono_cf6a2557b8ea
import Theorems.hex_4d.hex_b8.Thm_P2M_ChowFormHeightComparison__CF_A_exists_homog__564954837950

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) {q q' : Ideal A} :
    pr c t q ≤ pr c t q' ↔ q ≤ q' := by
  refine ⟨fun h a ha => ?_, pr_mono⟩
  obtain ⟨N, G, h1, rfl⟩ := exists_homog' hs hk a
  exact (mem_pr_homog h1).1 (h ((mem_pr_homog h1).2 ha))
end ChowFormHeightComparison₂.CF.A
