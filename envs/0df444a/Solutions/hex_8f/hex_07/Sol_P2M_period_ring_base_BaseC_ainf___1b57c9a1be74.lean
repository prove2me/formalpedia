-- Prove2me | solution 1 for P2M_period_ring_base_BaseC_ainf___1b57c9a1be74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:39:14.617484+00:00
-- url     : https://prove2.me/submissions/2cac34b9-8f0c-4f82-8070-719f51d13520

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Theorems.hex_4a.hex_4d.Thm_P2M_period_ring_base_BaseC___aB_f4bbae51a6fc
import Theorems.hex_9a.hex_83.Thm_period_ring_base_BaseC_aB_mem
import Theorems.hex_a9.hex_99.Thm_period_ring_base_BaseC_map_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseC
theorem _root_.solution : ∀ x ∈ Ainf' l, φ l x ∈ Ainf' l :=
  map_mem fun a => by rw [φ_aB]; exact aB_mem _
end period_ring_base.BaseC
