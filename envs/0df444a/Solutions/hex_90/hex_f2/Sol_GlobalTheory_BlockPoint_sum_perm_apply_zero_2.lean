-- Prove2me | solution 2 for GlobalTheory.BlockPoint.sum_perm_apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:04:15.685732+00:00
-- url     : https://prove2.me/submissions/069a851a-1baa-4fdd-90ef-f057fe2c7606

import Mathlib
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
import Definitions.hex_21.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormulaStatement
import Definitions.hex_49.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSymmetricImpliesSwapFlag
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithCalcSwapRegularStatement
import Definitions.hex_2c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentityStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegreeStatement
import Definitions.hex_fd.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneousStatement
import Definitions.hex_26.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifferenceStatement
import Definitions.hex_31.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricShiftOfIsometric
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPermApplyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.BlockPoint
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.BlockPoint
theorem _root_.solution (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ((σ 0 : ℕ) : ℝ) = (n.factorial : ℝ) * (n * (n + 1) / 2) := by
  let F : Fin (n + 1) → Finset (Equiv.Perm (Fin (n + 1))) :=
    fun i => Finset.univ.filter (fun σ => σ 0 = i)
  have hcard : ∀ i : Fin (n + 1), (F i).card = (F 0).card := by
    intro i
    refine Finset.card_bij (fun σ _ => Equiv.swap 0 i * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨Equiv.swap 0 i * τ, ?_, ?_⟩
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have htot : (n + 1) * (F 0).card = (n + 1).factorial := by
    have hsum : ∑ i : Fin (n + 1), (F i).card = Fintype.card (Equiv.Perm (Fin (n + 1))) := by
      rw [← Finset.card_univ]
      simpa [F] using (Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin (n + 1)) => σ 0)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    rw [Fintype.card_perm, Fintype.card_fin] at hsum
    simpa [hcard] using hsum
  have hF0 : (F 0).card = n.factorial := by
    rw [Nat.factorial_succ] at htot
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) htot
  have hsplit : ∑ σ : Equiv.Perm (Fin (n + 1)), ((σ 0 : ℕ) : ℝ) =
      ∑ i : Fin (n + 1), ∑ _σ ∈ F i, ((i : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (n + 1)) => σ 0)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ hσ => ?_
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hσ]
  rw [hsplit]
  have hsum_i : ∀ m : ℕ, ∑ i : Fin (m + 1), ((i : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      ring
  simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, hF0, ← Finset.mul_sum, hsum_i]
