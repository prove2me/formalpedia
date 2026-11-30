-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.tape_block_average
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:22:59.184198+00:00
-- url     : https://prove2.me/submissions/d8010a5e-b575-4237-a3ae-16e32f3aa9e9

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine

open MeasureTheory ProbabilityTheory STOC2027BoolCSP.Approximation
open scoped ENNReal

namespace PipeTape

theorem idx_lt {N b R : ℕ} (hR : N * b ≤ R) (j : Fin N) (i : Fin b) : j.val * b + i.val < R := by
  have h1 : (j.val + 1) * b ≤ N * b := Nat.mul_le_mul_right _ j.isLt
  have h2 : j.val * b + i.val < (j.val + 1) * b := by rw [Nat.add_mul, one_mul]; omega
  omega

/-- Cutting a tape into the first `N` blocks of `b` bits and the remaining bits. -/
def splitEquiv (N b R : ℕ) (hR : N * b ≤ R) :
    (Fin R → Bool) ≃ (Fin N → Fin b → Bool) × (Fin (R - N * b) → Bool) where
  toFun s := (fun j i => s ⟨j.val * b + i.val, idx_lt hR j i⟩,
    fun r => s ⟨N * b + r.val, by omega⟩)
  invFun p m := if h : m.val < N * b then
      p.1 ⟨m.val / b, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun hb => by
        simp [hb] at h)).2 h⟩ ⟨m.val % b, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hb => by
        simp [hb] at h)⟩
    else p.2 ⟨m.val - N * b, by omega⟩
  left_inv s := by
    funext m
    by_cases h : m.val < N * b
    · simp only [dif_pos h]
      congr 1; ext; exact Nat.div_add_mod' m.val b
    · simp only [dif_neg h]
      congr 1; ext; simp; omega
  right_inv p := by
    obtain ⟨σ, r⟩ := p
    ext j i
    · have hlt : j.val * b + i.val < N * b := by
        have h1 : (j.val + 1) * b ≤ N * b := Nat.mul_le_mul_right _ j.isLt
        have h2 : j.val * b + i.val < (j.val + 1) * b := by rw [Nat.add_mul, one_mul]; omega
        omega
      simp only [dif_pos hlt]
      have hb : 0 < b := Nat.pos_of_ne_zero fun hb => by subst hb; exact absurd i.isLt (by simp)
      have hdiv : (j.val * b + i.val) / b = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i.isLt, zero_add]
      have hmod : (j.val * b + i.val) % b = i.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      congr 2 <;> ext <;> simp [hdiv, hmod]
    · simp only
      rw [dif_neg (by omega)]
      congr 1; ext; simp

theorem tapeBlock_ofFn {N b R : ℕ} (hR : N * b ≤ R) (s : Fin R → Bool) (j : Fin N) (i : Fin b) :
    tapeBlock (List.ofFn s) b j i = s ⟨j.val * b + i.val, idx_lt hR j i⟩ := by
  simp [tapeBlock, List.getD_eq_getElem?_getD, idx_lt hR j i]

theorem sum_tape {N b R : ℕ} (hR : N * b ≤ R) (G : (Fin N → Fin b → Bool) → ℝ) :
    ∑ s : Fin R → Bool, G (fun j i => tapeBlock (List.ofFn s) b j i) =
      2 ^ (R - N * b) * ∑ σ : Fin N → Fin b → Bool, G σ := by
  simp_rw [tapeBlock_ofFn hR]
  rw [← (splitEquiv N b R hR).symm.sum_comp, Fintype.sum_prod_type]
  have : ∀ σ : Fin N → Fin b → Bool, ∑ r : Fin (R - N * b) → Bool,
      G (fun j i => (splitEquiv N b R hR).symm (σ, r) ⟨j.val * b + i.val, idx_lt hR j i⟩) =
      2 ^ (R - N * b) * G σ := by
    intro σ
    have h : ∀ r, (fun j i => (splitEquiv N b R hR).symm (σ, r) ⟨j.val * b + i.val, idx_lt hR j i⟩)
        = σ := fun r => congrArg Prod.fst ((splitEquiv N b R hR).apply_symm_apply (σ, r))
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  simp_rw [this, ← Finset.mul_sum]

instance seedLaw_finite (b : ℕ) (out : (Fin b → Bool) → ℚ) : IsFiniteMeasure (seedLaw b out) := by
  refine ⟨?_⟩
  unfold seedLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun s _ => ?_
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.inv_lt_top.2 (by positivity)

theorem pi_seedLaw (N b : ℕ) (out : (Fin b → Bool) → ℚ) :
    Measure.pi (fun _ : Fin N => seedLaw b out) =
      ∑ σ : Fin N → Fin b → Bool, (((2 : ℝ≥0∞) ^ b)⁻¹) ^ N •
        Measure.dirac (fun j => ((out (σ j) : ℚ) : ℝ)) := by
  classical
  refine Measure.pi_eq (μ := fun _ : Fin N => seedLaw b out) fun S hS => ?_
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hS' : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  simp_rw [Measure.smul_apply, Measure.dirac_apply' _ hS', smul_eq_mul]
  unfold seedLaw
  simp_rw [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (hS _), smul_eq_mul]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases h : (fun j => ((out (σ j) : ℚ) : ℝ)) ∈ Set.univ.pi S
  · rw [Set.indicator_of_mem h]
    simp only [Set.mem_pi, Set.mem_univ, true_implies] at h
    symm
    exact Finset.prod_eq_one fun j _ => by rw [Set.indicator_of_mem (h j)]; rfl
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
    obtain ⟨j, hj⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Set.indicator_of_notMem hj])

end PipeTape

open PipeTape in
theorem solution (N b R : ℕ) (hR : N * b ≤ R) (out : (Fin b → Bool) → ℚ)
    (F : (Fin N → ℝ) → ℝ) (hF : Measurable F) :
    (∑ s : Fin R → Bool, F (fun j => ((out (tapeBlock (List.ofFn s) b j) : ℚ) : ℝ))) / 2 ^ R =
      ∫ z, F z ∂(Measure.pi fun _ : Fin N => seedLaw b out) := by
  rw [pi_seedLaw]
  have hint : ∀ σ ∈ (Finset.univ : Finset (Fin N → Fin b → Bool)),
      Integrable F ((((2 : ℝ≥0∞) ^ b)⁻¹) ^ N • Measure.dirac (fun j => ((out (σ j) : ℚ) : ℝ))) := by
    intro σ _
    refine (integrable_dirac (by simp)).smul_measure ?_
    simp
  rw [integral_finsetSum_measure hint]
  simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  have hsum := sum_tape hR (fun σ => F (fun j => ((out (σ j) : ℚ) : ℝ)))
  simp only at hsum
  rw [hsum]
  have hc : ((((2 : ℝ≥0∞) ^ b)⁻¹) ^ N).toReal = 1 / 2 ^ (N * b) := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_pow]
    simp [pow_mul']
  simp_rw [hc]
  rw [← Finset.mul_sum]
  rw [show (2 : ℝ) ^ R = 2 ^ (R - N * b) * 2 ^ (N * b) by rw [← pow_add]; congr 1; omega]
  field_simp
