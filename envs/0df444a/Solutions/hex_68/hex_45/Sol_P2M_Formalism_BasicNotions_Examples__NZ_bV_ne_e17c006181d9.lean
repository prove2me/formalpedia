-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_bV_ne_e17c006181d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:37:02.013671+00:00
-- url     : https://prove2.me/submissions/c2b04fa1-8633-46b1-8643-6ce703662084

import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v : Fin P.nV) (s : Fin (P.n' v)) (i : IdxV P v s) : bV P v s i ≠ 0 := by
  unfold bV
  generalize_proofs hh
  intro h0
  have h1 := (hh.choose_spec.2 i).2.1
  rw [h0, MonomialOrder.leadingCoeff_zero] at h1
  exact zero_ne_one h1
end Formalism.BasicNotions.Examples₂.NZ
