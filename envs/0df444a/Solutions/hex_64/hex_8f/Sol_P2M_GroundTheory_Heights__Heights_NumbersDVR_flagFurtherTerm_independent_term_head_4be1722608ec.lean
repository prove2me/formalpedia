-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_term_head_4be1722608ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:53:28.129817+00:00
-- url     : https://prove2.me/submissions/150d7a95-8ef0-42d9-91ec-035314291cd1

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
theorem _root_.solution {N r : ℕ} (l : Fin r) (α : Fin N →₀ ℕ) (β : Fin r →₀ ℕ) (ν : Fin (N + r) →₀ ℕ)
    (hc : ∀ j, ν (Fin.castAdd r j) = α j) (hn : ∀ j, ν (Fin.natAdd N j) = β j) :
    term (Fin.natAdd N l) ν =
      (∏ j : Fin N, X (Sum.inr (Fin.castAdd r j)) ^ α j) *
        rename (Sum.map (Fin.natAdd N) (Fin.natAdd N)) (term l β) := by
  have hlt : ∀ j : Fin N, Fin.castAdd r j < Fin.natAdd N l := by
    intro j
    rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
    omega
  have hgt : ∀ j : Fin N, ¬ Fin.natAdd N l < Fin.castAdd r j := by
    intro j h
    rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  have hnn : ∀ j k : Fin r, (Fin.natAdd N j < Fin.natAdd N k ↔ j < k) := by
    intro j k
    simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  have h1 : (∏ j ∈ Finset.univ.filter (fun j => j < Fin.natAdd N l),
      (X (Sum.inr j) : MvPolynomial (Fin (N + r) ⊕ Fin (N + r)) ℤ) ^ ν j) =
      (∏ j : Fin N, X (Sum.inr (Fin.castAdd r j)) ^ α j) *
        ∏ j ∈ Finset.univ.filter (fun j => j < l), X (Sum.inr (Fin.natAdd N j)) ^ β j := by
    rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_add]
    simp only [hlt, if_true, hnn, hc, hn]
  have h3 : (∏ j ∈ Finset.univ.filter (fun j => Fin.natAdd N l < j),
      (X (Sum.inl j) : MvPolynomial (Fin (N + r) ⊕ Fin (N + r)) ℤ) ^ ν j) =
      ∏ j ∈ Finset.univ.filter (fun j => l < j), X (Sum.inl (Fin.natAdd N j)) ^ β j := by
    rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_add]
    simp only [hgt, if_false, Finset.prod_const_one, one_mul, hnn, hn]
  unfold term
  rw [h1, h3, hn l]
  simp only [map_mul, map_prod, map_pow, map_sum, rename_X, Sum.map_inl, Sum.map_inr]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
