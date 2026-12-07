-- Prove2me | solution 2 for GroundTheory.PAdicHodge.WittVector.teichmullerSeries_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:16.95822+00:00
-- url     : https://prove2.me/submissions/43f23081-9a4e-44fe-af7b-b111b4570fc9

import Mathlib
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
variable [CharP R p]
omit hp [CharP R p]
theorem solution (a : ℕ → R) (n : ℕ) :
    (WittVector.teichmullerSeries (p := p) a).coeff n = a n ^ p ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
