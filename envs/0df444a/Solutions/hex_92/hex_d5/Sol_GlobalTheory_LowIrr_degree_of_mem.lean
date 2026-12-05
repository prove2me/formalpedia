-- Prove2me | solution 1 for GlobalTheory.LowIrr.degree_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:26:28.781196+00:00
-- url     : https://prove2.me/submissions/e7f325ed-c2ef-4a91-9633-1e6d2e064a44

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Theorems.hex_81.hex_0a.Thm_GlobalTheory_LowIrr_eig_eq_of_mem
import Theorems.hex_68.hex_88.Thm_GlobalTheory_LowIrr_eig_inl
import Theorems.hex_1c.hex_81.Thm_GlobalTheory_LowIrr_eig_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr
theorem solution {P Q R S : ℕ} {x : ℚ} {k k' : ℕ} (hx : x - cPair R S = k) (hx' : x + cPair R S = k')
    {f : Pol P Q R S} (hf : f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x) {α : Ln P Q R S →₀ ℕ} (hα : α ∈ f.support) :
    α.degree = P * k + Q * k' + 2 * ((∑ i : Fin P, ∑ d : Fin S, α (Sum.inl i, Sum.inr d)) +
      ∑ j : Fin Q, ∑ c : Fin R, α (Sum.inr j, Sum.inl c)) := by
  have cx : (x : ℂ) - ((R : ℂ) - S) / 2 = k := by
    have := congrArg (fun q : ℚ => (q : ℂ)) hx
    simpa [cPair] using this
  have cx' : (x : ℂ) + ((R : ℂ) - S) / 2 = k' := by
    have := congrArg (fun q : ℚ => (q : ℂ)) hx'
    simpa [cPair] using this
  have hR : ∀ i : Fin P, ∑ c : Fin R, α (Sum.inl i, Sum.inl c) = k + ∑ d : Fin S, α (Sum.inl i, Sum.inr d) := by
    intro i
    have h := eig_eq_of_mem hf (Sum.inl i) hα
    rw [eig_inl] at h
    have : ((∑ c : Fin R, α (Sum.inl i, Sum.inl c) : ℕ) : ℂ) = ((k + ∑ d : Fin S, α (Sum.inl i, Sum.inr d) : ℕ) : ℂ) := by
      push_cast at h ⊢
      linear_combination h + cx
    exact_mod_cast this
  have hS : ∀ j : Fin Q, ∑ d : Fin S, α (Sum.inr j, Sum.inr d) = k' + ∑ c : Fin R, α (Sum.inr j, Sum.inl c) := by
    intro j
    have h := eig_eq_of_mem hf (Sum.inr j) hα
    rw [eig_inr] at h
    have : ((∑ d : Fin S, α (Sum.inr j, Sum.inr d) : ℕ) : ℂ) = ((k' + ∑ c : Fin R, α (Sum.inr j, Sum.inl c) : ℕ) : ℂ) := by
      push_cast at h ⊢
      linear_combination h + cx'
    exact_mod_cast this
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type]
  rw [Finset.sum_congr rfl fun i _ => congrArg (· + _) (hR i),
    Finset.sum_congr rfl fun j _ => congrArg (_ + ·) (hS j)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring
