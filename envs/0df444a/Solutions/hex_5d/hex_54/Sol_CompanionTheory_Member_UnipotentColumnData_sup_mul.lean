-- Prove2me | solution 1 for CompanionTheory.Member.UnipotentColumnData.sup_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:08:32.688631+00:00
-- url     : https://prove2.me/submissions/0cc2b09d-8fb1-4354-9c26-28e8d8c18697

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
import Theorems.hex_d3.hex_41.Thm_CompanionTheory_Member_UnipotentColumnData_entN_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]
namespace CompanionTheory.Member.UnipotentColumnData
theorem _root_.solution {N : ℕ} (n : ℕ) (a b : ℕ → ℕ) (hab : ∀ i, b i = a i + 1) (M M' : Mt g N)
    (hM : IsUniUp M) (hM' : IsUniUp M') :
    ∑ i ∈ Finset.range n, entN (M * M') (a i) (b i) =
      ∑ i ∈ Finset.range n, entN M (a i) (b i) + ∑ i ∈ Finset.range n, entN M' (a i) (b i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hab i]
  exact entN_mul M M' hM hM' (a i) (a i + 1) (Nat.lt_succ_self _) (fun b h1 h2 => absurd h2 (by omega))
end CompanionTheory.Member.UnipotentColumnData
