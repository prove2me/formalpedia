-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:08:30.507135+00:00
-- url     : https://prove2.me/submissions/d5ec56be-866c-4e93-b836-aac3ffb88dd8

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_49.hex_3f.Thm_P2M_ChowFormHeightComparison__CF_A_coeff_cone_9740ec6f0594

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
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution {q : Ideal A} {g : MvPolynomial (Fin m) R} :
    g ∈ pr c t q ↔ ∀ d, eval₂Hom c t (homogeneousComponent d g) ∈ q := by
  simp only [pr, Ideal.mem_comap, Ideal.mem_map_C_iff, coeff_cone]
end ChowFormHeightComparison₂.CF.A
