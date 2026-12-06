-- Prove2me | solution 1 for GlobalTheory.CommutingCapOperators.commute_cap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:50.955483+00:00
-- url     : https://prove2.me/submissions/b9eed2b6-bea4-46e3-a289-e53a0cdcce25

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_ff.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteCap
import Theorems.hex_74.hex_41.Thm_GlobalTheory_CommutingCapOperators_commute_Eop
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CommutingCapOperators
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CommutingCapOperators
theorem _root_.solution {T : Module.End ℂ (Sm E a)} (h : ∀ X : Lie E a, Commute T (lie E a X))
    (τ : E →+* ℂ) (u : ℂ) : Commute T (cap τ u) := by
  have h1 := commute_Eop h τ
  unfold cap Formalism.REAL.qdet
  refine Commute.sum_right _ _ _ fun σ _ => ?_
  refine (Int.commute_cast _ _).mul_right (Commute.list_prod_right _ _ fun x hx => ?_)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  unfold Formalism.REAL.Tm
  refine Commute.add_right ?_ (h1 _ _)
  split_ifs
  · exact (Algebra.commutes _ T).symm
  · exact Commute.zero_right _
end GlobalTheory.CommutingCapOperators
