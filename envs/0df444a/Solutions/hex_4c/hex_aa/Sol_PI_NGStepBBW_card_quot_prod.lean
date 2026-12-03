-- Prove2me | solution 1 for PI.NGStepBBW.card_quot_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:47.73216+00:00
-- url     : https://prove2.me/submissions/7391270c-21b8-43cb-a052-ee122c666d51

import Mathlib
import Definitions.hex_23.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SmithMat
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
import Theorems.hex_54.hex_43.Thm_PI_NGStepBBW_card_quot_span_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NGStepBBW
namespace PI.NGStepBBW
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {ι : Type} (s : Finset ι) (d : ι → R)
    (hd : ∀ i ∈ s, d i ≠ 0) :
    Nat.card (R ⧸ Ideal.span {∏ i ∈ s, d i}) = ∏ i ∈ s, Nat.card (R ⧸ Ideal.span {d i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.span_singleton_one]
    haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Nat.card_of_subsingleton (0 : R ⧸ ⊤)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      card_quot_span_mul (hd i (Finset.mem_insert_self i s)),
      ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))]
end PI.NGStepBBW
