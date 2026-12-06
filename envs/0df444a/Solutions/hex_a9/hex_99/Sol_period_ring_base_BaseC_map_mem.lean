-- Prove2me | solution 1 for period_ring_base.BaseC.map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:23:11.759881+00:00
-- url     : https://prove2.me/submissions/40bce1c0-ebef-457c-b84f-82b01c5134a0

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Theorems.hex_d5.hex_a1.Thm_period_ring_base_BaseC_map_u
import Theorems.hex_0e.hex_85.Thm_period_ring_base_BaseC_u_mem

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
theorem _root_.solution {f : B l →+* B l} (h1 : ∀ a, f (aB l a) ∈ Ainf' l) :
    ∀ x ∈ Ainf' l, f x ∈ Ainf' l := fun x hx =>
  (Subring.closure_le (t := (Ainf' l).comap f)).2 (by
    rintro y (⟨a, rfl⟩ | hy)
    · exact h1 a
    · rw [Set.mem_singleton_iff.1 hy]
      show f (u l) ∈ Ainf' l
      rw [map_u]
      exact u_mem) hx
end period_ring_base.BaseC
