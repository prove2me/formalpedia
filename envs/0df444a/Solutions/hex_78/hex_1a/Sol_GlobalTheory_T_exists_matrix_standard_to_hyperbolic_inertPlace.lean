-- Prove2me | solution 1 for GlobalTheory.T.exists_matrix_standard_to_hyperbolic_inertPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:49.832992+00:00
-- url     : https://prove2.me/submissions/6b4e1871-d2e1-465b-85f7-63aa53413ba2

import Mathlib
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlace
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_3b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlaceStatement
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_3e.hex_2e.Thm_GlobalTheory_InertHyperbolic_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] [IsAlgClosed C] (V : VF C), V.l ≠ 2 → (∀ s : ℕ → C, (∀ n : ℕ, V.Ge n (s (n + 1) - s n)) → ∃ x, ∀ n : ℕ, V.Ge n (x - s n)) → ∀ (O : Type) [CommRing O] [StarRing O] (em : ZMod 2 → (O →+* C)), (∀ a x, V.Ge 0 (em a x)) → (∀ a x, V.MM (em (a + 1) x - em a x ^ V.l)) → (∃ x, V.v (em 0 x - em 1 x) = 0) → (∀ a x, em a (star x) = em (a + 1) x) → ∃ gm : ZMod 2 → Matrix (Fin 2) (Fin 2) C, (∀ N : ℕ, ∃ M : Matrix (Fin 2) (Fin 2) O, ∀ a r s, V.Ge N (gm a r s - em a (M r s))) ∧ ∀ a (s s' : Fin 2), ∑ r, gm (a + 1) r s * gm a r s' = if s = s' then 0 else 1 := by
  first | exact @GlobalTheory.InertHyperbolic.main | exact GlobalTheory.InertHyperbolic.main | (intros; apply GlobalTheory.InertHyperbolic.main <;> assumption)
end _root_.GlobalTheory.T
