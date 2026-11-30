-- Prove2me | solution 1 for CompanionTheory.Member.UnipotentColumnData.uni_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:44:13.254053+00:00
-- url     : https://prove2.me/submissions/b01b8685-af03-499d-9acc-8e7fc251aadc

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField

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
theorem _root_.solution {N : ℕ} (M M' : Mt g N) (hM : IsUniUp M) (hM' : IsUniUp M') : IsUniUp (M * M') := by
  intro a b
  constructor
  · intro hba
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases lt_or_ge c a with hc | hc
    · rw [(hM a c).1 hc, zero_mul]
    · rw [(hM' c b).1 (lt_of_lt_of_le hba hc), mul_zero]
  · intro hab
    subst hab
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [(hM a a).2 rfl, (hM' a a).2 rfl, one_mul]
    · intro c _ hca
      rcases lt_or_gt_of_ne hca with hc | hc
      · rw [(hM a c).1 hc, zero_mul]
      · rw [(hM' c a).1 hc, mul_zero]
    · intro hn
      exact absurd (Finset.mem_univ a) hn
end CompanionTheory.Member.UnipotentColumnData
