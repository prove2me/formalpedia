-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:50:43.33896+00:00
-- url     : https://prove2.me/submissions/c636ba52-3563-4d29-8beb-eef2f15d97fe

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_f1.hex_73.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___smul_a09d2a8c5e23
import Theorems.hex_60.hex_a9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_psi_order_one_of_order_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
variable {ℓ : ℕ} (P : PsiData k ℓ)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hℓ : 1 ≤ ℓ) {z : LaurentSeries k} (hz : Ord 0 z) :
    (P.ψ z).coeff 0 = z.coeff 0 + z.coeff 1 * ψ₁ P := by
  set r := z - z.coeff 0 • (1 : LaurentSeries k) - z.coeff 1 • vv k with hrdef
  have hr : Ord 2 r := by
    intro i hi
    simp only [r, HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_one, vv,
      HahnSeries.coeff_single, smul_eq_mul]
    rcases (by omega : i < 0 ∨ i = 0 ∨ i = 1) with h | h | h
    · rw [hz i h, if_neg (by omega), if_neg (by omega)]; ring
    · subst h; simp
    · subst h; simp
  have hz' : z = z.coeff 0 • (1 : LaurentSeries k) + z.coeff 1 • vv k + r := by
    rw [hrdef]; abel
  rw [hz', map_add, map_add, ψ_smul, ψ_smul, P.ψ_one, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_smul, HahnSeries.coeff_smul, psi_order_one_of_order_two P hℓ hr 0 (by norm_num)]
  have e1 : (z.coeff 0 • (1 : LaurentSeries k) + z.coeff 1 • vv k + r).coeff 0 = z.coeff 0 := by
    rw [← hz']
  have e2 : (z.coeff 0 • (1 : LaurentSeries k) + z.coeff 1 • vv k + r).coeff 1 = z.coeff 1 := by
    rw [← hz']
  rw [e1, e2, HahnSeries.coeff_one, if_pos rfl, ψ₁, smul_eq_mul, smul_eq_mul, mul_one, add_zero]
end Formalism.WachCohomologyFacts.LaurentOrder
