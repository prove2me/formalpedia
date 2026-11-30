-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.exists_residue_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:33.130129+00:00
-- url     : https://prove2.me/submissions/b1d65147-9203-4537-83e2-93fdd1fba649

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Theorems.hex_8a.hex_b6.Thm_GlobalTheory_K5_OkBasis_fromInt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable [Algebra ℚ_[p] L]
variable [FiniteDimensional ℚ_[p] L]
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution (hφ : ∀ z, v (fromInt p L z) ≤ 1) (h1 : v (p : L) < 1) :
    ∃ (F : ℕ) (κ : Fin F → L), (∀ j, v (κ j) ≤ 1) ∧
      (∀ μ : Fin F → ℤ_[p], (∃ j, ¬ (p : ℤ_[p]) ∣ μ j) → v (∑ j, κ j * fromInt p L (μ j)) = 1) ∧
      ∀ x, v x ≤ 1 → ∃ μ : Fin F → ℤ_[p], v (x - ∑ j, κ j * fromInt p L (μ j)) < 1 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ F : ℕ, ∃ κ : Fin F → L, (∀ j, v (κ j) ≤ 1) ∧
      (∀ μ : Fin F → ℤ_[p], (∃ j, ¬ (p : ℤ_[p]) ∣ μ j) → v (∑ j, κ j * fromInt p L (μ j)) = 1) := by
    intro F
    induction F with
    | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun μ ⟨j, _⟩ => j.elim0⟩
    | succ F ih =>
      obtain ⟨κ, hκ, hu⟩ := ih
      obtain ⟨x, hx, hfar⟩ := hcon F κ hκ hu
      refine ⟨Fin.cons x κ, fun j => Fin.cases hx hκ j, fun μ hμ => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      by_cases h : (p : ℤ_[p]) ∣ μ 0
      · obtain ⟨j, hj⟩ := hμ
        have hs := hu (fun j => μ j.succ) (by
          refine Fin.cases (fun hj => absurd h hj) (fun j hj => ⟨j, hj⟩) j hj)
        obtain ⟨w, hw⟩ := h
        have hlt : v (x * fromInt p L (μ 0)) < 1 := by
          rw [hw, map_mul, map_mul, map_mul, map_natCast]
          exact (mul_le_of_le_one_left' hx).trans_lt ((mul_le_of_le_one_right' (hφ w)).trans_lt h1)
        rw [v.map_add_eq_of_lt_right (hs ▸ hlt), hs]
      · have hunit : IsUnit (μ 0) := by
          rw [PadicInt.isUnit_iff]
          exact le_antisymm (μ 0).2 (not_lt.1 fun h' => h ((PadicInt.norm_lt_one_iff_dvd _).1 h'))
        obtain ⟨w, hw⟩ := hunit.exists_left_inv
        refine le_antisymm (v.map_add_le ?_ (v.map_sum_le fun j _ => ?_)) ?_
        · rw [map_mul]; exact mul_le_one' hx (hφ _)
        · rw [map_mul]; exact mul_le_one' (hκ _) (hφ _)
        · have h2 := hfar fun j => -(w * μ j.succ)
          have h3 : x - ∑ j, κ j * fromInt p L (-(w * μ j.succ)) =
              fromInt p L w * (x * fromInt p L (μ 0) + ∑ j, κ j * fromInt p L (μ (Fin.succ j))) := by
            rw [mul_add, mul_left_comm, ← map_mul, hw, map_one, mul_one, Finset.mul_sum, sub_eq_add_neg,
              ← Finset.sum_neg_distrib]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [map_neg, map_mul]; ring
          rw [h3, map_mul] at h2
          exact h2.trans (mul_le_of_le_one_left' (hφ w))
  obtain ⟨κ, -, hu⟩ := hall (Module.finrank ℚ_[p] L + 1)
  have hli : LinearIndependent ℚ_[p] κ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    obtain ⟨j, -, hmax⟩ := Finset.univ.exists_max_image (fun i => ‖g i‖) ⟨i, Finset.mem_univ i⟩
    have hj0 : 0 < ‖g j‖ := (norm_pos_iff.2 hgi).trans_le (hmax i (Finset.mem_univ i))
    have hgj : g j ≠ 0 := norm_pos_iff.1 hj0
    let μ : Fin _ → ℤ_[p] := fun k => ⟨g k / g j, by
      rw [norm_div]; exact (div_le_one hj0).2 (hmax k (Finset.mem_univ k))⟩
    have h2 := hu μ ⟨j, by
      have : μ j = 1 := Subtype.ext (div_self hgj)
      rw [this, ← isUnit_iff_dvd_one]
      exact PadicInt.irreducible_p.not_isUnit⟩
    have h3 : ∑ k, κ k * fromInt p L (μ k) = (g j)⁻¹ • ∑ k, g k • κ k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, Algebra.smul_def, mul_comm, fromInt_apply, mul_comm (g j)⁻¹, ← div_eq_mul_inv]
    rw [h3, hg, smul_zero, map_zero] at h2
    exact zero_ne_one h2
  have := hli.fintype_card_le_finrank
  simp at this
end GlobalTheory.K5.OkBasis
