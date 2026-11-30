-- Prove2me | solution 1 for PI.ScalarPairDr.W.mem_orth_Xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:02:02.33306+00:00
-- url     : https://prove2.me/submissions/49d2f2d4-b08b-4e5d-813f-6ddf3ca1a894

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Theorems.hex_bf.hex_c0.Thm_PI_ScalarPairDr_W_mem_orth_span
import Theorems.hex_52.hex_47.Thm_PI_ScalarPairDr_W_Xplus_eq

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
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.ScalarPairDr.W
theorem _root_.solution (F : FlagG S r T) {v : S.V} :
    v ∈ orth S F.Xplus ↔ (∀ a, S.hT (F.e a) v = 0) ∧ S.hT F.z v = 0 := by
  rw [Xplus_eq, mem_orth_span]
  constructor
  · intro h
    exact ⟨fun a => h _ (Or.inl ⟨a, rfl⟩), h _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ x (⟨a, rfl⟩ | hx)
    · exact h1 a
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact h2
end PI.ScalarPairDr.W
