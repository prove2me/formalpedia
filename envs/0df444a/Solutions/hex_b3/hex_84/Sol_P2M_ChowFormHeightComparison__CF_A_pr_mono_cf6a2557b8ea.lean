-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_pr_mono_cf6a2557b8ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:51.74915+00:00
-- url     : https://prove2.me/submissions/febd0363-b43d-4db9-882a-216c1716da1f

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff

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
theorem _root_.solution {q q' : Ideal A} (h : q ≤ q') : pr c t q ≤ pr c t q' := Ideal.comap_mono (Ideal.map_mono h)
end ChowFormHeightComparison₂.CF.A
