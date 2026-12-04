-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.continuous_toBdRPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:43.1774+00:00
-- url     : https://prove2.me/submissions/0df57c57-7787-4248-abe3-eba7e2988c28

import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
import Definitions.hex_40.hex_1d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ContinuousToBdRPlus
import Theorems.hex_45.hex_01.Thm_Formalism_BasicNotions_CmpTie_Incl_toBdRPlus_mem_nhd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open Reformulated.AutPerF Ideal
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] [IsDomain R] [ValuationRing R] [CharZero R]
  [IsAlgClosed (FractionRing R)]
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution : Continuous (Acris.toBdRPlus p R) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, (Ideal.hasBasis_nhds_zero_adic (span {(p : Acris p R)})).tendsto_iff
    (BdRPlus.hasBasis_nhds_zero p R)]
  intro i _
  refine ⟨i.1 + i.2, trivial, fun x hx => ?_⟩
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  exact toBdRPlus_mem_nhd i.1 i.2 y
end Formalism.BasicNotions.CmpTie.Incl
