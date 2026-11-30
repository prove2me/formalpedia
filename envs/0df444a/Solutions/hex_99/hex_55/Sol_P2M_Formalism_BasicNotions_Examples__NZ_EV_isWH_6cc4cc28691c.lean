-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_EV_isWH_6cc4cc28691c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:27:12.996901+00:00
-- url     : https://prove2.me/submissions/e54e9fb1-f0bc-4df2-a165-e20a39e52166

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Theorems.hex_3b.hex_1b.Thm_Formalism_GradedWeylDivisibility_hwRowWeight
import Theorems.hex_5d.hex_a0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_nuV_anti_e430374a0320
import Theorems.hex_80.hex_a2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prodF_isWH_b9e98695915b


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
theorem _root_.solution : IsWeightedHomogeneous (om P) (EV P) (LamTot P) := by
  refine prodF_isWH P _ _ fun v s => ?_
  have h := hwRowWeight Kf (P.m + 1) (P.m + 1) le_rfl (nuV P v s) (nuV_anti P v s)
  have : rowNu (r := P.m + 1) (nuV P v s) = nuV P v s := by funext a; unfold rowNu; rw [dif_pos a.2]
  rwa [this] at h
end Formalism.BasicNotions.Examples₂.NZ
