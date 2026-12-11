-- Prove2me | solution 1 for HaoNing2026.fsx_prop22
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:00:30.517072+00:00
-- url     : https://prove2.me/submissions/d01be4e1-ec82-4e02-b49b-02ee9457292e

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

open HaoNing2026

namespace HaoNingAux_prop22

theorem det_mul_perm {Z : Type*} [AddCommGroup Z] {k : ℕ} (χ : Fin k → AddChar Z ℂ)
    (a b : Fin k → Z) :
    charDet χ a * charPerm χ b =
      ∑ σ : Equiv.Perm (Fin k), (Matrix.of fun i l => χ i (a l + b (σ l))).det := by
  unfold charDet charPerm
  simp only [Matrix.det_apply, Matrix.permanent, Matrix.of_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.smul_sum, smul_mul_assoc, Finset.mul_sum]
  congr 1
  symm
  refine Fintype.sum_equiv ((Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulLeft π)) _ _
    (fun σ => ?_)
  simp only [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
  congr 1
  show ∏ i, χ (π i) (b (σ i)) = ∏ i, χ ((π * σ⁻¹) i) (b i)
  rw [← Equiv.prod_comp σ (fun i => χ ((π * σ⁻¹) i) (b i))]
  simp

end HaoNingAux_prop22

open HaoNingAux_prop22

theorem solution {Z : Type*} [AddCommGroup Z] {k : ℕ} (χ : Fin k → AddChar Z ℂ)
    (a b : Fin k → Z) (h : charDet χ a * charPerm χ b ≠ 0) : HasDistinctSums a b := by
  by_contra hnot
  apply h
  rw [det_mul_perm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hσ : ¬ Function.Injective (fun i => a i + b (σ i)) := fun hinj => hnot ⟨σ, hinj⟩
  rw [Function.Injective] at hσ
  push Not at hσ
  obtain ⟨i, j, hij, hne⟩ := hσ
  refine Matrix.det_zero_of_column_eq hne (fun r => ?_)
  simp only [Matrix.of_apply]
  exact congrArg (χ r) hij
