-- Prove2me | solution 1 for period_ring_base.BaseC.ainf_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:18.205809+00:00
-- url     : https://prove2.me/submissions/1f2a1e5d-cb74-4d08-8392-4edc7c2d56f5

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Theorems.hex_91.hex_32.Thm_P2M_period_ring_base_BaseC___u_c4a9b67a40fb
import Theorems.hex_e5.hex_13.Thm_P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a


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
theorem _root_.solution : ∀ x ∈ Ainf' l, ι l x ∈ Plus l := fun x hx =>
  (Subring.closure_le (t := (Plus l).comap (ι l))).2 (by
    rintro y (⟨a, rfl⟩ | hy)
    · refine ⟨ACris.iota ℂ_[l] l (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) a), ?_⟩
      exact (Loc2.lift_mk₀ (iC l) (isUnit_iC_l l) (isUnit_image_period l) _).symm
    · rw [Set.mem_singleton_iff.1 hy]
      show ι l (u l) ∈ Plus l
      rw [ι_u]
      exact ⟨algebraMap ℚ_[l] (BdRp l) _, rfl⟩) hx
end period_ring_base.BaseC
