-- Prove2me | solution 1 for GlobalTheory.LowIrr.fockAct2_posOnly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:09.310553+00:00
-- url     : https://prove2.me/submissions/cad1d28a-f43d-4450-b987-9069876720e0

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_15.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormula
import Theorems.hex_b9.hex_77.Thm_Formalism_BasicNotions_TH_fockAct2_Eab
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
import Theorems.hex_9f.hex_65.Thm_GlobalTheory_CompactHarm_omE_nn
import Theorems.hex_0d.hex_ef.Thm_GlobalTheory_CompactHarm_omE_pp
import Theorems.hex_2b.hex_8c.Thm_GlobalTheory_LowIrr_pderiv_neg_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr
theorem solution (P Q R S : ℕ) (f : Pol P Q R S) (hf : ∀ l ∈ f.vars, linePos l = true) :
    (∀ c d : Fin R, fockAct2 P Q R S (Eab (.inl c) (.inl d)) f =
      GlobalTheory.Capelli.rowOp ℂ (zR P Q R S) c d f + (if c = d then (((P : ℂ) - Q) / 2) else 0) • f) ∧
    (∀ c d : Fin S, fockAct2 P Q R S (Eab (.inr c) (.inr d)) f =
      GlobalTheory.Capelli.rowOp ℂ (yS P Q R S) c d f + (if c = d then (((Q : ℂ) - P) / 2) else 0) • f) := by
  have h0 := pderiv_neg_eq_zero f hf
  constructor
  · intro c d
    rw [fockAct2_Eab, LinearMap.sum_apply, Fintype.sum_sum_type, GlobalTheory.Capelli.rowOp_apply,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [zR, Equiv.symm_apply_apply,
      GlobalTheory.CompactHarm.omE_pp (Sum.inl _, Sum.inl _) (Sum.inl _, Sum.inl _) rfl rfl,
      GlobalTheory.CompactHarm.omE_nn (Sum.inr _, Sum.inl _) (Sum.inr _, Sum.inl _) rfl rfl,
      h0 (Sum.inr _, Sum.inl _) rfl, mul_zero, neg_zero, zero_sub, add_zero,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Prod.mk.injEq, Sum.inl.injEq, true_and,
      Sum.inr.injEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    split_ifs
    · module
    · simp
  · intro c d
    rw [fockAct2_Eab, LinearMap.sum_apply, Fintype.sum_sum_type, GlobalTheory.Capelli.rowOp_apply,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [yS, Equiv.symm_apply_apply,
      GlobalTheory.CompactHarm.omE_pp (Sum.inr _, Sum.inr _) (Sum.inr _, Sum.inr _) rfl rfl,
      GlobalTheory.CompactHarm.omE_nn (Sum.inl _, Sum.inr _) (Sum.inl _, Sum.inr _) rfl rfl,
      h0 (Sum.inl _, Sum.inr _) rfl, mul_zero, neg_zero, zero_sub, zero_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Prod.mk.injEq, Sum.inr.injEq, true_and,
      Sum.inl.injEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    split_ifs
    · module
    · simp
