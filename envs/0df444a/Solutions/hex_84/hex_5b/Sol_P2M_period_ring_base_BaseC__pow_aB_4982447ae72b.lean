-- Prove2me | solution 1 for P2M_period_ring_base_BaseC__pow_aB_4982447ae72b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:41:55.488498+00:00
-- url     : https://prove2.me/submissions/b98bb50c-4b67-4580-bc50-3bb4647d2096

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Theorems.hex_4a.hex_4d.Thm_P2M_period_ring_base_BaseC___aB_f4bbae51a6fc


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
theorem _root_.solution (h : ℕ) (a : AInf ℂ_[l] l) :
    (φ l ^ h) (aB l a) = aB l ((WittVector.frobenius : AInf ℂ_[l] l →+* AInf ℂ_[l] l)^[h] a) := by
  induction h with
  | zero => rfl
  | succ n ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, φ_aB,
      Function.iterate_succ_apply']
end period_ring_base.BaseC
