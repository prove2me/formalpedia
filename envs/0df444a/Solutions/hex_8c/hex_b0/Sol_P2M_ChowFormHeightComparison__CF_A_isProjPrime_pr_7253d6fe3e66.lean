-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_isProjPrime_pr_7253d6fe3e66
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:18.053548+00:00
-- url     : https://prove2.me/submissions/1a693915-dfa1-42e5-89ae-373afde61649

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_cd.hex_b4.Thm_P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8
import Theorems.hex_2e.hex_1a.Thm_P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646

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
theorem _root_.solution (hk : t k = 1) (q : Ideal A) [q.IsPrime] : IsProjPrime (pr c t q) :=
  ⟨inferInstance, isHomog_pr q, k, X_notMem_pr hk q⟩
end ChowFormHeightComparison₂.CF.A
