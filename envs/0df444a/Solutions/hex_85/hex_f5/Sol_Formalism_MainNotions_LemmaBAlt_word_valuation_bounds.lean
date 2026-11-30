-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.word_valuation_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:07.698932+00:00
-- url     : https://prove2.me/submissions/35bfa46c-c291-49b3-acae-1c235c5f8df7

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_7e.hex_d8.Thm_Formalism_MainNotions_LemmaBAlt_twisted_column_lower_filtration
import Theorems.hex_3b.hex_08.Thm_Formalism_MainNotions_LemmaBAlt_twisted_column_upper_filtration
import Theorems.hex_75.hex_67.Thm_Formalism_MainNotions_LemmaBAlt_filtration_bound_later_columns
import Theorems.hex_3e.hex_82.Thm_Formalism_MainNotions_LemmaBAlt_prod_mem_filtration_sum
import Theorems.hex_5b.hex_a0.Thm_Formalism_MainNotions_LemmaBAlt_tau_sum_over_columns
import Theorems.hex_7e.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_lam1S_le
import Theorems.hex_b3.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_le_valS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution : WordValuationBounds := by
  intro N n _ LL B P I i
  have hj0 : i.val + 1 < N + 1 := by have := i.2; omega
  have hq : (⟨i.val + 1, hj0⟩ : Fin (N + 1)) = i.succ := rfl
  have hS : ∀ l : Fin N, l.val < i.val + 1 → l ∈ {j : Fin N | j ≤ i} := fun l hl => by
    show l ≤ i
    rw [Fin.le_def]; omega
  have hout : ∀ l : Fin N, i.val + 1 ≤ l.val → l ∉ {j : Fin N | j ≤ i} := fun l hl h => by
    have h' : l ≤ i := h
    rw [Fin.le_def] at h'; omega
  have hN : i.val + 1 ≤ N := by have := i.2; omega
  constructor
  · rw [flt_le_valS]
    unfold Psi
    rw [map_prod, ← tau_sum_over_columns P.mu i.succ (lastIdx n)]
    refine prod_mem_filtration_sum _ _ _ _ fun c _ => ?_
    have h0 := twisted_column_lower_filtration LL P {j : Fin N | j ≤ i} c (i.val + 1) hj0 hS
    rw [hq] at h0
    exact filtration_bound_later_columns LL 1 _ _ P.mu c _ (i.val + 1) hout h0 N hN (I c)
  · rw [flt_lam1S_le]
    unfold Psi
    rw [map_prod, ← tau_sum_over_columns P.mu i.succ 0, ← Finset.sum_neg_distrib]
    refine prod_mem_filtration_sum _ _ _ _ fun c _ => ?_
    have h0 := twisted_column_upper_filtration LL P {j : Fin N | j ≤ i} c (i.val + 1) hj0 hS
    rw [hq] at h0
    exact filtration_bound_later_columns LL (-1) _ _ P.mu c _ (i.val + 1) hout h0 N hN (I c)
end Formalism.MainNotions.LemmaBAlt
