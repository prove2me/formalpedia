-- Prove2me | solution 1 for GlobalTheory.NormSum.Mass.mass_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:17:26.007058+00:00
-- url     : https://prove2.me/submissions/6b6f79ee-c588-4408-9c78-d267d925eddc

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_a8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitCharacterUnitaryGroup
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsPairPoint
import Theorems.hex_78.hex_f2.Thm_GlobalTheory_NormSum_cls_finite_card_le
import Theorems.hex_7c.hex_96.Thm_GlobalTheory_StabOrder_gam_ne_zero_dvd_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Mass
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ}
namespace GlobalTheory.NormSum.Mass
theorem _root_.solution (D : D7) (d : ℕ) : 0 < mass D d := by
  have := (cls_finite_card_le D d).1
  have := Fintype.ofFinite (Cls D d (intG D d))
  have : Nonempty (Cls D d (intG D d)) := ⟨Quotient.mk'' 1⟩
  unfold mass
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_pos (fun h _ => ?_) Finset.univ_nonempty
  have := (GlobalTheory.StabOrder.gam_ne_zero_dvd_invariant D d _ le_rfl h.out).1
  positivity
end GlobalTheory.NormSum.Mass
