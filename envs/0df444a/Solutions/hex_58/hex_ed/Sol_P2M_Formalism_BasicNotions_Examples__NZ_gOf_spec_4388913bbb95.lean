-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:30:07.294438+00:00
-- url     : https://prove2.me/submissions/8a588a06-ff29-4baa-a60c-e53e12a32bcb

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ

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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (L : P.Tup) (hL : P.IsLatTup L) : (levB P hp).smul (gOf P hp L hL) (standardTuple P) = L :=
  (exists_trans P hp L hL).choose_spec
end Formalism.BasicNotions.Examples₂.NZ
