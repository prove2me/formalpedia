-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.QmRowForm.double_row_increasing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:22:29.173818+00:00
-- url     : https://prove2.me/submissions/87a528c3-49c1-4606-8c5a-dcd4cca07ca1

import Definitions.hex_7e.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_Development
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_6f.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_DoubleRowIncreasing
import Theorems.hex_76.hex_b2.Thm_PI_UnitaryGroupMassFormula_QmRowForm_qminorRow_skew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmRowForm
namespace PI.UnitaryGroupMassFormula.QmRowForm
theorem _root_.solution : DblInc := by
  intro A _ _ n t E hE a b u
  have inner : ∀ σ : Equiv.Perm (Fin t),
      (∑ τ : Equiv.Perm (Fin t), (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : A) *
        (List.ofFn fun k : Fin t => Tm E (u - (t : ℂ) + 1 + ((k : ℕ) : ℂ)) (a (σ k)) (b (τ k))).prod) =
        PI.qminorRow E a b u := by
    intro σ
    have e : PI.qminorRow E (a ∘ σ) b u = ∑ τ : Equiv.Perm (Fin t), ((Equiv.Perm.sign τ : ℤ) : A) *
        (List.ofFn fun k : Fin t => Tm E (u - (t : ℂ) + 1 + ((k : ℕ) : ℂ)) (a (σ k)) (b (τ k))).prod := rfl
    calc _ = ((Equiv.Perm.sign σ : ℤ) : A) * ∑ τ : Equiv.Perm (Fin t), ((Equiv.Perm.sign τ : ℤ) : A) *
          (List.ofFn fun k : Fin t => Tm E (u - (t : ℂ) + 1 + ((k : ℕ) : ℂ)) (a (σ k)) (b (τ k))).prod := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Int.cast_mul, mul_assoc]
      _ = PI.qminorRow E a b u := by
          rw [← e, qminorRow_skew E hE, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
            Units.val_one, Int.cast_one, one_mul]
  unfold doubleRowFormSum
  rw [Finset.sum_congr rfl (fun σ _ => inner σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
end PI.UnitaryGroupMassFormula.QmRowForm
