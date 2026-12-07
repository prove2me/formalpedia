-- Prove2me | solution 1 for P2M_period_ring_base_BaseC_ainf___6d43ae6c9c0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:50:16.47775+00:00
-- url     : https://prove2.me/submissions/a04f02b3-e298-4d06-b0bd-abe3a7dbbba1

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Theorems.hex_e0.hex_71.Thm_P2M_period_ring_base_BaseC___aB_6686263a62a6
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
theorem _root_.solution (g : GQ l) : ∀ x ∈ Ainf' l, σB g x ∈ Ainf' l :=
  map_mem fun a => by
    obtain ⟨a', h⟩ := σ_aB g a
    rw [h]; exact aB_mem _
end period_ring_base.BaseC
