-- Prove2me | solution 1 for GlobalTheory.T.capelli_highest_weight_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:26:37.684288+00:00
-- url     : https://prove2.me/submissions/72b24c56-feb1-4c1a-860e-fa19c5d2b2e0

import Mathlib
import Definitions.hex_d7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishing
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ab.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishingStatement
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_5e.hex_5a.Thm_GlobalTheory_Capelli_pderiv_swap
import Theorems.hex_19.hex_8c.Thm_GlobalTheory_KFixIrr_mem_chiOne
import Theorems.hex_06.hex_1b.Thm_GlobalTheory_MixedHW_eab_kc
import Theorems.hex_66.hex_d4.Thm_GlobalTheory_MixedHW_fock_action_mixed_capelli_inl
import Theorems.hex_94.hex_23.Thm_GlobalTheory_MixedHW_fock_action_mixed_capelli_inr
import Theorems.hex_f3.hex_aa.Thm_GlobalTheory_MixedHW_pderiv_neg_zero
import Theorems.hex_42.hex_97.Thm_GlobalTheory_MixedHW_trace_eab
import Theorems.hex_af.hex_5c.Thm_P2M_GlobalTheory_MixedHW_eab_kc__ff4854bf930a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CompactHarm
namespace GlobalTheory.MixedHW
variable {P Q R S : ℕ}
theorem mixed_hw_harm : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k →
    x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ f : Formalism.BasicNotions.TH.Pol P Q R S, f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x →
    (∀ l ∈ f.vars, Formalism.BasicNotions.TH.linePos l = true) →
    (∀ i j : Fin (P + Q), i < j → GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S) i j f = 0) ∧
    (∀ i : Fin (P + Q), GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S) i i f =
      GlobalTheory.LowIrr.kap P Q k k' i • f) ∧
    ∀ (c : Fin R) (d : Fin S), ∑ i, MvPolynomial.pderiv (GlobalTheory.LowIrr.zR P Q R S (c, i))
      (MvPolynomial.pderiv (GlobalTheory.LowIrr.yS P Q R S (d, i)) f) = 0 := by
  intro P Q R S x k k' hk hk' f hf hpos
  rw [GlobalTheory.KFixIrr.mem_chiOne] at hf
  have hk2 : ((x : ℂ) - ((cPair R S : ℚ) : ℂ)) = (k : ℂ) := by exact_mod_cast hk
  have hk2' : ((x : ℂ) + ((cPair R S : ℚ) : ℂ)) = (k' : ℂ) := by exact_mod_cast hk'
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
    rcases a with a | a <;> rcases b with b | b
    · have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ hij
      have h1 := fock_action_mixed_capelli_inl (Q := Q) (R := R) (S := S) a b f
      rw [hf _ (eab_kc a b), trace_eab, if_neg (by simpa using hab), if_neg hab] at h1
      simpa using h1.symm
    · rw [GlobalTheory.Capelli.mixedOp_apply]
      simp only [GlobalTheory.LowIrr.zR, GlobalTheory.LowIrr.yS, Equiv.symm_apply_apply]
      have h1 : ∀ c : Fin R, pderiv ((Sum.inr b, Sum.inl c) : Ln P Q R S) f = 0 :=
        fun c => pderiv_neg_zero f hpos _ rfl
      have h2 : ∀ d : Fin S, pderiv ((Sum.inl a, Sum.inr d) : Ln P Q R S) f = 0 :=
        fun d => pderiv_neg_zero f hpos _ rfl
      simp [h1, h2]
    · exfalso
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def, Fin.coe_castAdd,
        Fin.coe_natAdd] at hij
      omega
    · have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ hij
      have h1 := fock_action_mixed_capelli_inr (P := P) (R := R) (S := S) b a f
      rw [hf _ (eab_kc' b a), trace_eab, if_neg (by simpa using hab.symm), if_neg hab.symm] at h1
      have : GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S)
        (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inr b)) f = -0 := by
        rw [← neg_eq_iff_eq_neg]; simpa using h1.symm
      simpa using this
  · intro i
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rcases a with a | a
    · have h1 := fock_action_mixed_capelli_inl (Q := Q) (R := R) (S := S) a a f
      rw [hf _ (eab_kc a a), trace_eab, if_pos rfl, if_pos rfl] at h1
      have hlt : ((finSumFinEquiv (Sum.inl a : Fin P ⊕ Fin Q) : Fin (P + Q)) : ℕ) < P := by
        simp [finSumFinEquiv_apply_left]
      rw [GlobalTheory.LowIrr.kap, if_pos hlt, ← hk2]
      rw [mul_one] at h1
      rw [sub_smul, h1, add_sub_cancel_right]
    · have h1 := fock_action_mixed_capelli_inr (P := P) (R := R) (S := S) a a f
      rw [hf _ (eab_kc' a a), trace_eab, if_pos rfl, if_pos rfl] at h1
      have hlt : ¬ ((finSumFinEquiv (Sum.inr a : Fin P ⊕ Fin Q) : Fin (P + Q)) : ℕ) < P := by
        simp [finSumFinEquiv_apply_right]
      rw [GlobalTheory.LowIrr.kap, if_neg hlt, ← hk2']
      rw [mul_one] at h1
      rw [neg_smul, add_smul, h1]
      abel
  · intro c d
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    simp only [GlobalTheory.LowIrr.zR, GlobalTheory.LowIrr.yS, Equiv.symm_apply_apply]
    rcases a with a | a
    · rw [pderiv_neg_zero f hpos _ rfl, map_zero]
    · rw [GlobalTheory.Capelli.pderiv_swap, pderiv_neg_zero f hpos _ rfl, map_zero]
end GlobalTheory.MixedHW
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k → x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ f : Formalism.BasicNotions.TH.Pol P Q R S, f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x → (∀ l ∈ f.vars, Formalism.BasicNotions.TH.linePos l = true) → (∀ i j : Fin (P + Q), i < j → GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S) i j f = 0) ∧ (∀ i : Fin (P + Q), GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S) i i f = GlobalTheory.LowIrr.kap P Q k k' i • f) ∧ ∀ (c : Fin R) (d : Fin S), ∑ i, MvPolynomial.pderiv (GlobalTheory.LowIrr.zR P Q R S (c, i)) (MvPolynomial.pderiv (GlobalTheory.LowIrr.yS P Q R S (d, i)) f) = 0 := by
  first | exact @GlobalTheory.MixedHW.mixed_hw_harm | exact GlobalTheory.MixedHW.mixed_hw_harm | (intros; apply GlobalTheory.MixedHW.mixed_hw_harm <;> assumption)
