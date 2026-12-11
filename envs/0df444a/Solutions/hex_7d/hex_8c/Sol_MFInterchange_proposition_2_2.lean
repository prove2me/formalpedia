-- Prove2me | solution 1 for MFInterchange.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:53:05.270888+00:00
-- url     : https://prove2.me/submissions/2ffb47fd-23f1-48da-8a57-49d07674bf8b

import Definitions.hex_e3.hex_30.Def_MFInterchange_Model
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_ea.hex_3c.Thm_MFInterchange_lemma_C_2


open Finset Matrix MFInterchange
namespace InterchangePort

private theorem row_twice (i k : ℕ) :
    2 * ∑ j ∈ range k, ((j : ℝ) - i) = (k : ℝ)^2 - (2 * i + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, (by ring : ((k : ℝ) + 1)^2 - (2 * i + 1) * (k + 1) =
      ((k : ℝ)^2 - (2 * i + 1) * k) + 2 * (k - i))]

theorem energy_content {d n : ℕ} (lam : Omega d n) :
    energy lam = -(1 / (n : ℝ)) * (contentSum lam : ℝ) := by
  classical
  have hmap : ∀ a ∈ lam.val.cells, a.1 ∈ range d := by
    rintro ⟨i,j⟩ hm
    exact mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hm).trans_le
      ((lam.val.colLen_anti 0 j (Nat.zero_le _)).trans lam.property.2))
  have hsum : 2 * (contentSum lam : ℝ) =
      ∑ i : Fin d, ((rows lam i : ℝ)^2 - (2 * (i : ℕ) + 1) * rows lam i) := by
    unfold contentSum
    push_cast
    rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
    change _ = ∑ i : Fin d, ((lam.val.rowLen i.val : ℝ)^2 -
      (2 * (i.val : ℝ) + 1) * (lam.val.rowLen i.val : ℝ))
    rw [Fin.sum_univ_eq_sum_range (fun j => (lam.val.rowLen j : ℝ)^2 -
      (2 * (j : ℝ) + 1) * (lam.val.rowLen j : ℝ))]
    apply sum_congr rfl
    intro i hi
    change 2 * ∑ c ∈ lam.val.row i, ((c.2 : ℝ) - c.1) = _
    rw [YoungDiagram.row_eq_prod, sum_product]
    simpa [rows] using row_twice i (lam.val.rowLen i)
  rw [sum_sub_distrib] at hsum
  unfold energy
  rw [show -(∑ i : Fin d, (rows lam i : ℝ)^2) +
      ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * rows lam i = -(2 * (contentSum lam : ℝ)) by linarith]
  ring
end InterchangePort
open MFInterchange Matrix Finset
namespace InterchangePort

private def rowShape (d n : ℕ) (hd : 2 ≤ d) : Omega d n := by
  let cells : Finset (ℕ × ℕ) := {0} ×ˢ range n
  let shape : YoungDiagram := ⟨cells, by
    intro b a hab hb
    change b ∈ ({0} : Finset ℕ) ×ˢ range n at hb
    change a ∈ ({0} : Finset ℕ) ×ˢ range n
    simp only [mem_product, mem_singleton, mem_range] at hb ⊢
    exact ⟨Nat.eq_zero_of_le_zero (hab.1.trans_eq hb.1), hab.2.trans_lt hb.2⟩⟩
  refine ⟨shape, ?_, ?_⟩
  · change cells.card = n
    simp [cells]
  · by_contra! h
    have hc := YoungDiagram.mem_iff_lt_colLen.mpr h
    change (d, 0) ∈ ({0} : Finset ℕ) ×ˢ range n at hc
    simp at hc
    omega

private theorem tensor_perm {d n : ℕ} (U : Matrix.specialUnitaryGroup (Fin d) ℂ)
    (σ : Equiv.Perm (Fin n)) : Q n U * P d σ = P d σ * Q n U := by
  classical
  ext x y
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, of_apply, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h (z : Fin n → Fin d) : x = z ∘ σ.symm ↔ z = x ∘ σ := by
    constructor
    · intro e; subst x; ext i; simp
    · rintro rfl; ext i; simp
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold Q tensorPow
  simp only [of_apply, Function.comp_apply]
  exact (Equiv.prod_comp σ (fun i => (U : Matrix _ _ ℂ) (x i) (y (σ.symm i)))).symm.trans
    (by simp)


theorem proposition_2_2 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (∀ (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n)),
      Q n U * P d σ = P d σ * Q n U) ∧
    (∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ, Ham d n * Q n U = Q n U * Ham d n) ∧
    (∀ σ : Equiv.Perm (Fin n), Ham d n * P d σ = P d σ * Ham d n) ∧
    Ham d n = ∑ lam : Omega d n, (energy lam : ℂ) • Pi lam ∧
    ∀ lam : Omega d n, energy lam = -(1 / (n : ℝ)) * (contentSum lam : ℝ) := by
  classical
  have res := (KWSpectrum.Estimator.eq_2_4_projections (rowShape d n hd)).2.2.2.2.1
  have spec : Ham d n = ∑ lam : Omega d n, (energy lam : ℂ) • Pi lam := by
    calc
      _ = Ham d n * ∑ lam : Omega d n, Pi lam := by rw [show ∑ lam : Omega d n, Pi lam = 1 from res, mul_one]
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun lam _ => lemma_C_2 d n hd hn lam
  refine ⟨tensor_perm, ?_, ?_, spec, energy_content⟩
  · intro U
    rw [spec, sum_mul, mul_sum]
    apply sum_congr rfl
    intro lam _
    rw [Matrix.smul_mul, Matrix.mul_smul, (show Pi lam * Q n U = Q n U * Pi lam from
      (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.2.1 _)]
  · intro σ
    rw [spec, sum_mul, mul_sum]
    apply sum_congr rfl
    intro lam _
    rw [Matrix.smul_mul, Matrix.mul_smul, (show Pi lam * P d σ = P d σ * Pi lam from
      (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.2.2.1 σ)]
end InterchangePort

open MFInterchange

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (∀ (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n)),
      Q n U * P d σ = P d σ * Q n U) ∧
    (∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ, Ham d n * Q n U = Q n U * Ham d n) ∧
    (∀ σ : Equiv.Perm (Fin n), Ham d n * P d σ = P d σ * Ham d n) ∧
    Ham d n = ∑ lam : Omega d n, (energy lam : ℂ) • Pi lam ∧
    ∀ lam : Omega d n, energy lam = -(1 / (n : ℝ)) * (contentSum lam : ℝ) := InterchangePort.proposition_2_2 d n hd hn
